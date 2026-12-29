import VersoManual
import Book

open Verso Doc
open Verso.Genre Manual

structure Listing where
  path : String
  anchor : String
  url : String
  deriving Lean.FromJson

structure Collection where
  directory : String
  guide : String
  anchor : String
  files : Array Listing
  deriving Lean.FromJson

-- Load source as data. Imports and local notation belong to the chapter's
-- own Lake project. In particular no commands from a listing run here.
def readCollection (c : Collection) : IO (Part Manual) := do
  let root : System.FilePath := "../chapters"
  let mut parts : Array (Part Manual) := #[]
  let mut links : Array (ListItem (Doc.Block Manual)) := #[]
  for item in c.files do
    let src ← IO.FS.readFile (root / c.directory / item.path)
    let meta : PartMetadata := {tag := some (.provided item.anchor)}
    let link := Doc.Inline.link (genre := Manual) #[.text "Source on GitHub"] item.url
    let back := Doc.Inline.link (genre := Manual) #[.text "Module index"] ("#" ++ c.anchor)
    let code := Doc.Block.code (genre := Manual) (src.replace "\r\n" "\n")
    let page := Part.mk #[.text item.path] item.path (some meta)
      #[.para #[link, .text "  ·  ", back], code] #[]
    parts := parts.push page
    links := links.push ⟨#[.para #[.link #[.code item.path] ("#" ++ item.anchor)]]⟩
  let title := "Algorithms and Lean proofs"
  let meta : PartMetadata := {tag := some (.provided c.anchor)}
  return .mk #[.text title] title (some meta)
    #[.para #[.text c.guide], .ul links] parts

def fullBook (base : Part Manual) : IO (Part Manual) := do
  let raw ← IO.FS.readFile "chapters.json"
  let data ← IO.ofExcept (Lean.Json.parse raw)
  let chapters ← IO.ofExcept (Lean.fromJson? (α := Array Collection) data)
  unless chapters.size == base.subParts.size do
    throw (IO.userError "The catalogue and the Verso book have different chapter counts.")
  let mut sections : Array (Part Manual) := #[]
  for chapter in base.subParts, collection in chapters do
    let library ← readCollection collection
    let nav := Doc.Block.para (genre := Manual)
      #[.link #[.text s!"Browse all {collection.files.size} Lean files"] ("#" ++ collection.anchor)]
    let .mk hd title meta intro subs := chapter
    sections := sections.push (.mk hd title meta (intro.push nav) (subs.push library))
  return base.withSubparts sections

def config : Config where
  emitHtmlSingle := true
  emitHtmlMulti := false
  htmlDepth := 1
  sourceLink := some "https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/main/book"

-- Preserve the document tree, including the original text of checked Lean blocks.
-- The print and portable HTML renderers consume this export from Verso.
partial def printTree (p : Part Manual) : Lean.Json :=
  Lean.Json.mkObj [
    ("title", Lean.toJson p.titleString),
    ("blocks", Lean.toJson p.content),
    ("sections", .arr (p.subParts.map printTree))
  ]

def exportPrint : ExtraStep := fun _ _ cfg _ doc => do
  IO.FS.createDirAll cfg.destination
  IO.FS.writeFile (cfg.destination / "book.json") (printTree doc).compress

def main (args : List String) : IO UInt32 := do
  let book ← fullBook (%doc Book)
  manualMain book (options := args) (config := config) (extraSteps := [exportPrint])
