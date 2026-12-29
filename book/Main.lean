import VersoManual
import Book

open Verso Doc
open Verso.Genre Manual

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

def main := manualMain (%doc Book) (config := config) (extraSteps := [exportPrint])
