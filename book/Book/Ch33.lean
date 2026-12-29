import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "When a point lies on a segment" =>
%%%
tag := "ch33"
%%%

[Computational Geometry](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/33%20-%20Computational%20Geometry)

A point lies on the line through two endpoints. Which additional test tells you whether it lies on the closed segment between them?

Describe a segment by starting at A and moving a fraction `t` of the displacement from A to B. Fractions between zero and one include both endpoints. This gives a clear mathematical definition of membership, but a program receiving a candidate point P would still have to find an appropriate fraction.

A second description needs only arithmetic and comparisons. Compute the signed area determinant of the two displacements from A to B and from A to P. Require it to vanish. Then check that each coordinate of P lies between the two endpoint coordinates, allowing either endpoint order. Together these tests capture membership even when the segment has length zero.

# An extension beyond the endpoint

Let A be (1, 2) and B be (5, 4). The displacement is (4, 2). For P at (3, 3), the displacement from A is (2, 1). The determinant is 4 times 1 minus 2 times 2, which vanishes. Both coordinates pass the box test. Indeed, taking half the displacement reaches P.

Now try Q at (7, 5). Its displacement is (6, 3), so the determinant still vanishes. But 7 exceeds the maximum horizontal coordinate of 5. Reaching Q requires a fraction of three halves, outside the permitted interval. The check records the zero determinant together with this failed bound.

```lean
example : (4 * 3 - 2 * 6 : Int) = 0 ∧ 7 > 5 := by decide
```

# Recover the missing fraction

[`onSegment_iff`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/33%20-%20Computational%20Geometry/ComputationalGeometry/Segments.lean#L120)

```
theorem onSegment_iff {a b p : Point K} : OnSegment a b p
      ↔ orient a b p = 0 ∧ InBox a b p
```

Over an ordered field, the forward implication follows by substituting the segment formula. Its determinant expands to zero, and each coordinate is a weighted average of the two endpoint values. For the reverse implication, first look for a coordinate in which the endpoints differ. If their horizontal coordinates differ, divide the horizontal displacement to P by the horizontal displacement to B.

The box inequality puts that quotient between zero and one. The zero determinant then forces the vertical coordinate to agree with the same parameter. If only the vertical coordinates differ, exchange the roles of the coordinates. If neither differs, the box is a single point. Its bounds force P to equal A, so the parameter zero works.

This equivalence uses exact equality. A tolerance for a nearly zero determinant changes the geometric predicate and needs its own specification.

# Practice

A and B both equal (2, 3). Would testing only the determinant ever reject a candidate? What happens to (2, 4)?

*Solution.* The first displacement is zero, so every determinant vanishes. The box requires the vertical coordinate to equal 3 and rejects (2, 4).
