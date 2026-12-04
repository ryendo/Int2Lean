# Choosing a certificate

Each operation takes a result computed by the caller. The default Julia API accepts IntervalArithmetic.jl objects directly. Other producers, including MATLAB with INTLAB and C++ with kv, can submit the same operation through TOML. Generation returns a `Formalization`. Call `verify(p)` to replay it or `write_lean(path,p)` to save the module. A vector of artifacts shares one Lean invocation. A scalar output can be a point, an endpoint pair, a `Bounds`, or an interval from IntervalArithmetic.jl.

## Interval geometry

| Operation passed to `formalize` | Inputs | Submitted result |
|---|---|---|
| `:infsup`, `:midrad` | Two point inputs, respectively endpoints or center and nonnegative radius | Exact resulting box |
| `:inf`, `:sup`, `:mid`, `:rad`, `:diam` | One interval | Enclosure of the endpoint, midpoint, radius, or diameter |
| `:mag`, `:mig` | One interval | Enclosure of the maximum or minimum absolute value |
| `:distance` | Two intervals | Enclosure of the Hausdorff distance |
| `:hull`, `:intersection` | Two intervals | Exact endpoints, or `nothing` for an empty intersection |
| `:bisect` | One interval | Two intervals meeting at its exact midpoint. The theorem `cover` characterizes membership in their union. |
| `:subset`, `:interior`, `:disjoint`, `:overlap`, `:contains` | Two intervals, or an interval and a point for `:contains` | `true` or `false`. Interior requires strict inclusion at both endpoints. Touching closed intervals overlap. |

```julia
verify(formalize(:intersection, (0,1), (2,3); result=nothing))
verify(formalize(:midrad, 3, 1//2; result=(5//2,7//2)))
```

## Scalar functions and entrywise maps

`scalar_proof(op, a[,b]; result, power, depth)` handles scalar boxes. `map_proof` takes matching vectors or matrices and applies the same operation to each entry. Repeated input and output blocks share proofs.

- Arithmetic includes `:add`, `:sub`, `:mul`, `:divide`, `:neg`, `:reciprocal`, `:abs`, `:square`, `:sqrt`, integer `:power`, and pointwise `:min` and `:max`. Use `map_proof(:mul,A,B;result=C)` or `formalize(:hadamard,A,B;result=C)` for entrywise multiplication. `formalize(:mul,A,B;result=C)` on matrices proves the matrix product.
- Elementary functions include `:exp`, `:log`, `:sin`, `:cos`, `:tan`, `:asin`, `:acos`, `:atan`, `:sinh`, `:cosh`, `:tanh`, `:asinh`, `:acosh`, `:atanh`, `:erf`, and Julia's normalized `:sinc`. Division, negative powers, and tangent need certified pole exclusion. Inverse trigonometric functions use their principal real branch. Square root accepts a zero endpoint.
- `ComplexBox(real_box, imaginary_box)` represents a closed rectangle. `complex_proof` checks scalar addition, subtraction, negation, multiplication, division, conjugation, absolute value, and squared absolute value. Complex multiplication uses independent rectangular components. The denominator rectangle in a division must exclude the origin.

```julia
verify(scalar_proof(:power, (-2,-1); power=-2, result=(1//4,1)))
verify(map_proof(:square, [(0,1),(-2,3)]; result=[(0,1),(0,9)]))
verify(complex_proof(:abs, ComplexBox(3,4); result=5))
```

## Vector and matrix operations

| Julia entry point | Mathematical quantity |
|---|---|
| `norm_proof(A,s; p=1, 2, Inf)` | Flattened entrywise norm. For a matrix, `p=2` or `:fro` is the Frobenius norm. |
| `opnorm_proof(A,s; p=1, 2, Inf)` | Maximum absolute column sum, largest singular value, or maximum absolute row sum, including rectangular matrices |
| `reduction_proof(op,A,s)` | `:sum`, `:mean`, `:minimum`, `:maximum` over all entries, or `:trace` for square matrices |
| `scale_proof(A,t,C)`, `transpose_proof(A,C)` | Scalar multiplication with one shared scalar, and matrix transpose |
| `dot_proof(x,y,s)`, `outer_proof(x,y,C)`, `matvec_proof(A,x,y)` | Real inner product, outer product, and matrix–vector product |
| `determinant_proof(A,s)` | Enclosure of the Mathlib determinant |
| `inverse_proof(A,C)` | Regularity and enclosure of the Mathlib matrix inverse |
| `solve_proof(A,B,X)` | Regularity and unique solution of AX=B for every input, with one or more right-hand sides |
| `condition_proof(A,invbox,s; p, normA, normInv)` | Regularity and enclosure of the product of the two induced norms. Submit the inverse box and both norm enclosures. |
| `pd_proof(A; margin=q)` | Mathlib positive definiteness for each symmetric member. The checker certifies A−qI positive semidefinite for the supplied strictly positive rational q. |
| `psd_proof(A)` | Mathlib positive semidefiniteness for every **symmetric** member of the submitted real matrix family |
| `indexed_eigen_proof(A,k,s; mass=B)` | The kth smallest real eigenvalue, with multiplicity, of a symmetric definite pencil. Omit `mass` for the ordinary problem. |
| `eigen_proof(A,s)` | Real row-wise or global inclusion, 2×2 isolated real roots with `isolate=true`, or a global complex rectangle with `s::ComplexBox` for a real matrix |

For a diagonal definiteness check, Lean checks the lower endpoint and validity of each distinct diagonal interval. For dense symmetric members, row dominance is sufficient when the off-diagonal magnitude sum fits below the diagonal lower bound, after subtracting the requested margin for strict positivity. Other dense cases use the rational LDL certificate. [Definiteness lemmas](../Intval2Lean/Dominance.lean)

### Numbered eigenvalues

`indexed_eigen_proof(A,k,bracket; mass=nothing, method=:auto, name="indexedEigenvalue")`, `eigen_proof(A,bracket; index=k, mass=B)` and `formalize(:eigenindex,A,B; index=k,result=bracket)` accept an externally computed enclosure. The CLI uses `operation="eigenindex"`, a one-based integer `index`, `A`, an optional `B`, and an interval `result`. To use tridiagonal TOML storage set `format="symmetric_tridiagonal"` with arrays `diagonal` and `offdiagonal` of lengths n and n−1.

For every covered pair the theorem gives a nondecreasing list of n real values satisfying
`det(A − t B) = det(B) ∏ᵢ (values[i] − t)` for every real t, with `values[k]` inside the supplied closed interval. The generalized theorem includes Mathlib's `B.PosDef`. The lemma `Intval2Lean.Indexed.RankedEigenvalue.exists_eigenvector` gives an enclosed value and a nonzero real vector satisfying the pencil equation. Dense point certificates additionally export `concrete_result` for the literal inputs. For uncertain dense coefficients, `SymmetricFamily` ranges over matrices inside every original box with equal mirrored entries. The generated module certifies that their intersections admit a symmetric matrix.

Given endpoints ℓ and u, the checker verifies that the negative indices of A−ℓB and uB−A are at most k−1 and n−k. Strict negatives exclude endpoint zeros from each count. Mathlib's spectral theorem and invariance of the real quadratic signature under congruence connect these two counts to the ordered characteristic roots. Julia computes exact rational witnesses. Lean checks factor identities, residual inequalities and signs without computing eigenvalues.

| Method | Witness and scope |
|---|---|
| `:ldl` | Dense rational signed factors of a lower bound on each shifted matrix. Julia accounts for interval error in the diagonal and changes basis when a nonzero off-diagonal pair has zero diagonal. Lean checks a right inverse, the residual's diagonal dominance, and the negative pivot budget. A separate factor proves strict positivity of the mass. Factor generation takes cubic arithmetic work and rational bit sizes may grow. |
| `:counts` | Diagonal interval families with a positive diagonal mass, and symmetric tridiagonal families with that same mass structure. For a tridiagonal matrix, twice the largest off-diagonal magnitude bounds the lost diagonal margin. Equal consecutive coefficient pairs share a count, and a balanced tree adds counts for disjoint index sets. Symmetric CSC inputs with these patterns are recognized directly. |
| `:auto` | Uses structured counts when available. If a tridiagonal count is inconclusive at order ≤64, tries dense factorization. An explicit `:ldl` permits dense elimination for larger sparse inputs when the caller has budgeted for it. |

The tridiagonal comparison can be too coarse for tightly spaced eigenvalues. Dense interval residuals can also be inconclusive. Julia reports `ProofWitnessUnavailable` when a sufficient witness fails. Supply the original problem and bracket to verify any enclosure obtained from an external solver, including a VEIGS run. Intval2Lean implements its own certification methods for the numbered-eigenvalue problem described by Liu and Yanagisawa. [Upstream veigs](https://github.com/yuuka-math/veigs)

### Operator norms

The Euclidean operator norm checker first tries the row/column (Schur) upper bound and column lower bounds. It can then use the Gram matrix. For small difficult cases it prepares a rational LDLᵀ certificate for u²I−AᵀA and a direction v for the lower bound. A floating-point SVD can suggest v. Lean checks ‖Av‖² ≥ l²‖v‖² and v ≠ 0 using exact rational data. Pass `vector=[...]` to supply your own direction. Automatic SVD search is limited to inputs with both dimensions at most 64. The dense LDLᵀ spectral fallback is limited to Gram order 64. The bounds obtained from interval enclosures can be conservative.

Determinants of block triangular matrices recurse only into the diagonal blocks. General blocks use pivoted elimination with exact interval witnesses for the row updates. If a pivot cannot be separated from zero, the automatic path uses division-free cofactor expansion on blocks of order at most six. `method=:laplace` explicitly requests cofactor expansion inside unstructured blocks. Its worst-case cost grows factorially.

For a complex spectral rectangle, Lean applies Mathlib's Gershgorin theorem over ℂ to the complexification of each real matrix. The global checker uses a common interval for the diagonal and a common magnitude bound for the off-diagonal. A rectangle certifies inclusion of the spectrum. The real 2×2 isolation certificate additionally counts and separates eigenvalues.

## Expressions and calculus

```julia
xy = (x=(1,2), y=(3,4))
proofs = [
    expression_proof(:(x*y + log(x)), xy, (3,9)),
    polynomial_proof([1,0,2], (1,2), (3,9)),
    derivative_proof(:(x*y+x^2), xy, (5,8); wrt=:x),
    gradient_proof(:(x*y), xy, [(3,4),(1,2)]),
    jacobian_proof([:(x*y), :(x+y)], xy, [(3,4) (1,2); (1,1) (1,1)]),
    integral_proof(:(x^2), (0,1), (1//4,2//5); partitions=16),
    root_proof(:(x^2-2), (1,2))
]
verify(proofs)
```

Expressions use quoted Julia syntax, named input intervals, finite numeric literals, pi, arithmetic, integer powers, and supported elementary functions. The translator reads the syntax tree as data. It accepts no callbacks, macros, assignments, or arbitrary Lean code. Scalar `:asin`, `:acos`, and `:acosh` have dedicated checkers and currently require standalone or entrywise calls. The analytic checkers have different supported expression subsets. For example, certifying a value of `abs` across zero does not establish differentiability there.

The polynomial theorem uses Mathlib’s `Polynomial.eval`. Coefficients may be interval-valued and run from the constant term upward. Gradient positions follow the named tuple's variable order. Jacobian rows follow the expression order. The coordinate derivative uses Mathlib's `HasDerivAt` and `deriv`. The root theorem proves existence **and uniqueness** in the supplied bracket when the interval Newton test succeeds. The definite integral uses Mathlib's interval integral. The expression, differentiation, integration, and root paths use pinned LeanCert soundness lemmas. These paths evaluate rational interval expressions during replay. `depth` controls Taylor depth where supported and `partitions` controls the integral partition.

## TOML and dispatch

A producer writes the operation, any options, the input boxes and the claimed result. Use `read_claim(path)` or `read_claim(io)` from Julia. In the CLI, `check claim.toml Output.lean` reads a file and `check - Output.lean` reads standard input. Both run the same checker as the native API.

| TOML endpoint | Exact real value |
|---|---|
| `2` or `"2"` | The integer 2. Quoted integers can have arbitrary length. |
| `"1/10"` | The rational 1/10. The denominator must be positive. |
| `"f64:3fb999999999999a"` | The stored binary64 approximation to 0.1, exactly 3602879701896397/36028797018963968. |

A bit pattern has 16 hexadecimal digits, most significant first, including leading zeros. Both signed zeros denote real zero. Endpoints must be finite and ordered. A bare TOML floating-point literal is rejected. For higher-precision endpoints, export their exact rational values. For an interval, write `[lo, hi]`. A single endpoint denotes a point interval. In a dense matrix, `values` is an array of rows. A scalar answer uses `format = "interval"` even when the input is a matrix. For example, the numbered eigenvalue input supplies a matrix `A`, an optional mass matrix `B`, a one-based `index`, and an interval `result`. [Product claim](../examples/product.toml) · [Indexed eigenvalue claim](../examples/indexed-eigen.toml)

For MATLAB/INTLAB, the writer obtains the infimum and supremum of each real `intval` and serializes them with `num2hex`. For C++/kv, the writer reads the `lower()` and `upper()` values of `kv::interval<double>`. The helpers cover dense matrices and individual boxes. For large sparse or structured data, emit its TOML layout directly to retain compression. A proof concerns exactly the data encoded by the producer. [MATLAB/Octave writer](../interop/intlab/intval2lean_write_value.m) · [C++ writer](../interop/kv/intval2lean.hpp) · [MATLAB binary64 representation](https://www.mathworks.com/help/matlab/ref/num2hex.html)

Run `julia --project=. bin/intval2lean.jl operations` for the registry. Use `A`, optionally `B`, and `result` for positional numeric operands. `format="vector"` takes `values`, `"interval"` takes `value`, `"boolean"` takes a Boolean `value`, `"complex"` takes `real` and `imag`, and `"empty"` represents an empty intersection. For matrix layouts and their semantics, see the [guide to large matrices](guide.md#large-matrices). For functions of named variables, supply `formula` and a `domain` table with parallel `variables` and `bounds` arrays. A Jacobian takes a list of `formulas`. Root certificates take a formula and the bracket in `result`. Integration takes its domain in `A`. The operation-specific options include `index`, `p` (1, 2, or the string `"Inf"`), `power`, `depth`, `method`, `variable`, `wrt`, `partitions`, `direction`, `normA`, and `normInv`.

[Norm claim](../examples/norm.toml) · [Derivative claim](../examples/derivative.toml) · [Julia examples](../examples/basics.jl)

## Coverage

The kv and INTLAB manuals cover specialist packages in addition to elementary interval analysis. Intval2Lean accepts finite closed real boxes, rectangular complex scalar boxes and nonempty real matrices. Infinite bounds, NaI/decorations, interval unions as arithmetic inputs, complex interval matrix arithmetic, arbitrary eigenpair isolation, general nonlinear systems, ODE integration, and global optimization are outside this release. A valid enclosure can still be too tight for an available sufficient checker. In that case the certificate fails and the caller's result stays visible for inspection.

[IntervalArithmetic.jl manual](https://juliaintervals.github.io/IntervalArithmetic.jl/stable/) · [kv interval arithmetic](https://verifiedby.me/kv/interval/index-e.html) · [INTLAB toolbox](https://www.tuhh.de/ti3/rump/intlab/) · [Pinned LeanCert source](https://github.com/alerad/leancert/tree/621a43d7cf21f87872392a01e874f2f1dbddc926)
