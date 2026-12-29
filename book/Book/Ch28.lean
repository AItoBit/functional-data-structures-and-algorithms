import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "The price of moving away from a fit" =>
%%%
tag := "ch28"
%%%

[Matrix Operations](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/28%20-%20Matrix%20Operations)

If one constant must stand in for three measurements, how much squared error do you add by moving that constant one unit away from the mean?

A matrix turns a vector of parameters into a vector of predictions. Subtract those predictions from the observed data to get the residual. The function `energy` measures a vector by taking its dot product with itself. Finding a least-squares fit means choosing parameters that minimize the energy of the residual.

The normal equations identify a candidate by testing the residual against every column of the matrix. If all those dot products vanish, the residual is perpendicular to every change in the predictions that a parameter adjustment could produce. This is enough to compare the candidate with every competing choice at once.

# Three measurements and one column

Take the measurements 1, 4 and 7. Use a single column of three ones, so the model predicts the same number in every row. The normal equation says that three times this number equals 12. With the resulting prediction of 4 the residual is (−3, 0, 3). Its entries sum to zero, and its energy is 18.

Change the prediction to 5. The residual becomes (−4, −1, 2), with energy 21. Each prediction moved by one unit, so the change vector has energy 3. The increase from 18 to 21 is precisely that amount. The same calculation works for any displacement, including a negative one.

```lean
example : (-4 : Int)^2 + (-1)^2 + 2^2 =
    ((-3)^2 + 0^2 + 3^2) + 3 * 1^2 := by decide
```

# Make both cross terms vanish

[`least_squares_identity`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/28%20-%20Matrix%20Operations/MatrixOperations/LeastSquares.lean#L37)

```
theorem least_squares_identity {A : Matrix m n K} {b : m → K} {x : n → K}
    (h : (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ b) (y : n → K) :
    energy (residual A b y) =
      energy (residual A b x) + energy (A *ᵥ (y-x))
```

The identity is stated for finite row and column types over an ordered field. Assume `x` solves the normal equations. For arbitrary parameters `y`, linearity expresses the new residual as the old residual minus the matrix applied to `y - x`. Thus the proof only needs to expand one dot product of a difference with itself.

The expansion has two square terms and two cross terms. Move the matrix in a cross term to the other side of the dot product by transposing it. The normal equations make the transposed matrix times the old residual zero. Symmetry handles the second cross term. What remains is the original energy plus a sum of squares, which is always nonnegative.

Two different parameter vectors can make identical predictions. The energy identity still proves optimality in that case, while uniqueness needs an additional condition.

# Practice

What is the energy for a constant prediction of 2? Find it without recomputing the residual entries.

*Solution.* The prediction moves by −2 in each of three rows. Add three times its square to 18, giving 18 + 12 = 30.
