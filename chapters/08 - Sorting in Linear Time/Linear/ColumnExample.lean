import Linear.ColumnPacking

namespace CLRS.Linear.Column

def chapterArray (xs : List ℕ) : Seq ℕ := fun i => xs[i]?.getD 0
def readExample (a : Seq ℕ) := (List.range 18).map a

def exA := [10,8,12,16,4,18,14,7,1,9,15,3,5,17,6,11,2,13]
def exB := [4,8,10,12,16,18,1,3,7,9,14,15,2,5,6,11,13,17]
def exC := [4,12,1,9,2,11,8,16,3,14,5,13,10,18,7,15,6,17]
def exD := [1,2,4,9,11,12,3,5,8,13,14,16,6,7,10,15,17,18]
def exE := [1,3,6,2,5,7,4,8,10,9,13,15,11,14,17,12,16,18]
def exF := [1,2,3,5,6,7,4,8,9,10,13,15,11,12,14,16,17,18]

theorem example_step1 : readExample (fun i => columns 6 (chapterArray exA) i) = exB := by
  simp only [columns,contiguous,← selection_sorted]
  decide +kernel

theorem example_step2 : readExample (chapterArray exB ∘ packIndex 6 3) = exC := by
  decide +kernel

theorem example_step3 : readExample (fun i => columns 6 (chapterArray exC) i) = exD := by
  simp only [columns,contiguous,← selection_sorted]
  decide +kernel

theorem example_step4 : readExample (chapterArray exD ∘ unpackIndex 6 3) = exE := by
  decide +kernel

theorem example_step5 : readExample (fun i => columns 6 (chapterArray exE) i) = exF := by
  simp only [columns,contiguous,← selection_sorted]
  decide +kernel

/-- Figure 8.5 works below the uniform size guarantee. Its last three
stages are combined into one shifted pass. -/
theorem example_steps6to8 :
    readExample (fun i => shifted 6 18 (chapterArray exF) i) =
      [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := by
  simp only [shifted,contiguous,← selection_sorted]
  decide +kernel

end CLRS.Linear.Column
