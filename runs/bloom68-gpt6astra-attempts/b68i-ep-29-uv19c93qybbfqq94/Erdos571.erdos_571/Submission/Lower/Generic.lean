import Submission.Lower.Generic.Finite
import Submission.Lower.Generic.Polynomials

/-!
# Graph-specific generic finite fibers

For a finite balanced rooted graph and an explicit bipartition, the fixed
characteristic-two polynomial family has finite rooted fibers at every
algebraically independent coefficient tuple. The coefficient model contains
`a` independent full boxes of monomials in `2*b` endpoint variables, of box
degree `d = (b*r+1)*b`.

The main namespace is `Submission.Lower.Generic`:

* `Coeff`, `RootCoord`, `NonrootCoord`, `fixedPresentation`: fixed labels and
  the family, with all same-part vertex collisions excluded, roots included;
* `edgePolynomial`, `degreeOf_edgePolynomial_le`: the actual endpoint
  polynomial and its box-degree bound;
* `generic_fibers_finite`: finiteness and the fixed geometric cardinal bound
  for every independent coefficient tuple and every root assignment;
* `exists_exceptional`: a nonzero exceptional coefficient polynomial using
  the completed geometry bridge, now with its graph-specific input proved;
* `exists_uniform_bound`: a field-independent bound outside that polynomial,
  valid in arbitrary fields, in particular all finite fields of characteristic 2.

The proof comprises coordinate-projection generic points, full-rank box
interpolation, pivot elimination, and balancedness of overlapping rooted-copy
unions. There are no extra generic-finiteness or dimension premises. The
positivity assumptions `0 < a < b`, needed in subsequent lower-bound counting,
are not necessary for this geometric result.
-/
