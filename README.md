# Int2Lean.jl

**Turn results from verified computation libraries such as INTLAB, kv, and IntervalArithmetic.jl into theorems that Lean can check and other Mathlib proofs can use.**

The default workflow uses IntervalArithmetic.jl. Pass its interval objects directly to Int2Lean. If you compute in MATLAB with INTLAB, in C++ with kv, or in another language, supply the same inputs, operation and proposed result in a TOML file or stream. Int2Lean prepares the proof in Julia. Lean independently checks the claim for the exact submitted endpoints. Matrix enclosures quantify over every member of the input family, and ranked spectral claims cover its symmetric members.

Version 0.4 covers numbered eigenvalues of symmetric definite pencils, real and complex scalar arithmetic, interval geometry, vector and matrix norms, determinants, solves and spectra. It also certifies polynomial ranges, derivatives, Jacobians, definite integrals and isolated scalar roots. The [operation guide](docs/operations.md) lists the Julia signatures, supported domains, TOML schema and verification limits. The [runnable Julia examples](examples/basics.jl) combine twelve certificates in one replay.

**Presentation.** The slides follow a product from IntervalArithmetic.jl, INTLAB, or kv through proof generation in Julia and verification in Lean. They also explain packed products, ranked eigenvalues and measured replay costs. [Download the slides (PDF)](docs/slides/int2lean.pdf) · [Beamer source](docs/slides/int2lean.tex). To rebuild the PDF, run `pdflatex int2lean.tex` twice from `docs/slides`.

For example, if the first matrix is a row with entries in `[1,2]` and `[-1,1]` and the second is the column `[2,3]`, the following certifies that their product lies in `[-1,7]`.

```julia
using IntervalArithmetic, Int2Lean

a = [bareinterval(1, 2) bareinterval(-1, 1)]
b = reshape([bareinterval(2), bareinterval(3)], 2, 1)
answer = fill(a[1]*b[1] + a[2]*b[2], 1, 1)   # computed by IntervalArithmetic.jl
p = product_proof(a, b, answer; name="ExternalProduct")

verify(p)                              # returns true after successful kernel replay
write_lean("ExternalProduct.lean", p)
```

The resulting declaration can be imported and used by name in another proof.

```lean
theorem result (A : Family inputA) (B : Family inputB) :
    Encloses output (A.val * B.val) :=
  enclosed_mul termBounds (by decide +kernel) A B
```

Here `Family inputA` is the type of real matrices lying in the specified entry intervals. The theorem's full name in this example is `Int2Lean.Generated.Case_ExternalProduct.result`. The [TOML input](examples/product.toml) encodes this same example. A [second generated product proof](examples/mul.lean) shows the concrete rational term witnesses.

## Install and run

Use Julia 1.10 or newer within the 1.x series and an installation of [Elan](https://github.com/leanprover/elan) that puts `lake` on your path. The tested environment uses Julia **1.10.14** and Lean **4.33.1**. The repository pins the Julia dependencies, Lean toolchain, Mathlib revision, and LeanCert revision. Clone the private repository using a GitHub account with access.

```sh
gh repo clone ryendo/Int2Lean
cd Int2Lean
julia --project=. -e 'using Pkg; Pkg.instantiate()'
lake exe cache get
lake build
julia --project=. bin/int2lean.jl check examples/product.toml
```

The initial dependency download and common-lemma build are one-time costs. Replay of an emitted module uses Lake and the pinned Lean project. It can run on a machine without Julia once those Lean dependencies are available.

## Use results from another language

Both examples below compute the product above in the source library and export its input and result intervals. For this example, the native Julia API and the TOML reader produce byte-for-byte identical Lean modules.

**MATLAB with INTLAB.** From the repository root in an initialized INTLAB session, run the following. The same example works in GNU Octave with its interval package loaded (`pkg load interval`).

```matlab
addpath('interop/intlab', 'examples')
intlab_product('product.toml')
```

Then run `julia --project=. bin/int2lean.jl check product.toml Product.lean`. To export your own matrices, write the claim header and call `int2lean_write_value(fid, A)` under the corresponding table. Use `int2lean_write_value(fid, bracket, 'interval')` for a scalar bound such as an eigenvalue enclosure. [Example](examples/intlab_product.m) · [MATLAB writer](interop/intlab/int2lean_write_value.m)

**C++ with kv.** With Boost headers installed, set `KV_ROOT` to the directory containing `kv/interval.hpp`. Build the example and pipe its output directly into the verifier.

```sh
c++ -std=c++17 -O1 -frounding-math -ffp-contract=off -I"$KV_ROOT" examples/kv_product.cpp -o kv_product
./kv_product | julia --project=. bin/int2lean.jl check - Product.lean
```

The C++ writer reads entries through a row/column callback, so it works with different matrix containers. Both writers preserve finite binary64 endpoints bit for bit. For any other language, export the operation and supported data layouts using exact rational strings or binary64 bit patterns. [C++ example](examples/kv_product.cpp) · [C++ writer](interop/kv/int2lean.hpp) · [TOML format](docs/operations.md#toml-and-dispatch)

## Certify an eigenvalue by number

Supply the **one-based index in ascending order**, counting multiplicity, and the enclosure obtained from your solver. Omit `mass` for the ordinary symmetric eigenproblem. A supplied mass matrix is part of the verified data.

```julia
using Int2Lean

A = [4 1 0; 1 5 1; 0 1 9]
B = [2 1 0; 1 2 0; 0 0 2]
bracket = (3308373//1000000, 3308374//1000000)
proof = indexed_eigen_proof(A, 2, bracket; mass=B, name="MiddlePencilRoot")
verify(proof)
write_lean("MiddlePencilRoot.lean", proof)
```

For this example, `concrete_result` has no matrix arguments. It proves that the specified `B` is positive definite and that the second eigenvalue of `A x = λ B x` belongs to **[3.308373, 3.308374]**. For interval input, `result` gives the enclosure simultaneously for every admissible symmetric realization of each input. Lean also checks that the families have members.

The rank is fixed by a nondecreasing list of all roots of the characteristic determinant. In the generated theorem the Julia index `2` becomes `1 : Fin 3`. Closed endpoints allow `[2,2]` to certify both the first and second eigenvalues of `Diagonal([4,2,2])`. The same interval fails for the third index. See the [operation guide](docs/operations.md#numbered-eigenvalues), [Julia example](examples/indexed_eigen.jl) and [TOML pencil](examples/indexed-eigen.toml).

## Norms and Mathlib interoperability

```julia
using Int2Lean, LinearAlgebra
A = Diagonal([3,4])
F = norm_proof(A, 5; p=2, name="Frobenius")
S = opnorm_proof(A, 4; p=2, name="Spectral")
verify([F,S])
```

The first certificate uses the Frobenius norm, √(3²+4²). The second uses the largest singular value, 4. Both export Mathlib norm statements. In Lean, `open scoped Matrix.Norms.Frobenius` or `open scoped Matrix.Norms.L2Operator` selects the interpretation of `‖A‖`. The induced infinity norm uses `Matrix.Norms.Operator`. The induced 1-norm uses the same norm on the transpose. Flattened entrywise norms use Mathlib's elementwise norm or its finite-dimensional ℓ¹ space.

Matrix entries live in `Matrix (Fin m) (Fin n) ℝ`. Membership in a `Box` is definitionally membership in Mathlib's `Set.Icc`. Theorems expose `Matrix.det`, `Matrix.trace`, `Matrix.PosDef`, `Matrix.PosSemidef`, `Polynomial.eval`, `Module.End.HasEigenvalue`, Mathlib's matrix inverse, and its derivative and integral. A separate [Lean client](examples/MathlibClient.lean) imports generated modules and proves inequalities in Mathlib notation. Run `julia --project=. examples/mathlib.jl` to compile both sides of this example. [Mathlib matrix norms](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Matrix/Normed.lean) · [Mathlib Euclidean operator norm](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/CStarAlgebra/Matrix.lean)

## Matrix arithmetic and spectral guarantees

| Julia call | Supplied answer | Theorem |
|---|---|---|
| `sum_proof(A, B, C)` | Matrix of intervals | Every entry of the sum lies in `C`. |
| `difference_proof(A, B, C)` | Matrix of intervals | Every entry of the difference lies in `C`. |
| `product_proof(A, B, C)` | Rectangular matrix of intervals | The ordinary matrix product lies in `C`. |
| `quotient_proof(A, B, C)` | Matrix of intervals | Every admissible divisor has nonzero determinant and the right quotient **A B⁻¹** lies in `C`. |
| `eigen_proof(A, ranges)` | One interval per row | Every real eigenvalue lies in the union of the supplied intervals, using row-wise Gershgorin bounds. |
| `eigen_proof(A, Bounds(lo,hi))` | One global interval | Every real eigenvalue lies in that interval, using bounds on diagonal and off-diagonal entries. |
| `eigen_proof(A, ComplexBox(re,im))` | Global complex rectangle | Every complex eigenvalue of every admissible real matrix lies in the rectangle. |
| `eigen_proof(A, [lo,hi]; isolate=true)` | Two disjoint intervals, lower first | For every admissible real 2×2 matrix there is exactly one real eigenvalue in each interval, and the two exhaust the real spectrum. |

Addition, subtraction, and multiplication treat distinct input occurrences independently. For example, `formalize(:sub,A,A;result=C)` quantifies over two independent matrices from the same family. General spectral enclosures give inclusion. The dedicated 2×2 mode also proves existence and separation. For dense compact families, pass a single `Bounds(lo,hi)` to use the block spectral checker without expanding the matrix. Sparse row enclosures retain their individual endpoints. Counting individual eigenvalues in higher dimensions requires additional evidence beyond the global and row inclusion checks.

## Large matrices

In Julia, pass a native `SparseMatrixCSC` or `Diagonal` when available. External producers can preserve the same structure through TOML layouts such as `sparse`, `diagonal`, or `symmetric_tridiagonal`. A few constructors also express large dense families exactly.

| Representation | Example | Interpretation |
|---|---|---|
| Symmetric tridiagonal | `SymTridiagonal(diagonal, offdiagonal)` | The ranked checker stores one interval per diagonal or adjacent pair. |
| Sparse coordinates | `sparse_bounds(m,n,[(i,j,(lo,hi)), ...])` | One-based coordinates. Every missing entry is exactly zero. Duplicate coordinates are rejected. |
| Constant dense bounds | `UniformMatrix(m,n,(-1,2))` | Each of the m×n entries may independently take any value in the interval. |
| Periodic dense bounds | `TiledMatrix(tile,row_copies,col_copies)` | Repeat the small interval tile vertically and horizontally. Real values vary independently across copies. |
| Dense background with exceptions | `background_bounds(m,n,(-r,r),entries)` | All unlisted positions have the stated interval. A listed position replaces it, including when the replacement is exactly zero. |
| Ordinary dense arrays | `Matrix` of intervals, finite point numbers, or endpoint pairs | The exporter reads the entries of the supplied matrix. |

This bidiagonal interval family has at most two stored entries per row.

```julia
n = 10_000
A = sparse_bounds(n,n,Iterators.flatten((
    ((i,i,(2,3)) for i in 1:n),
    ((i,i+1,(-1//4,1//4)) for i in 1:n-1))))
p = eigen_proof(A,fill((7//4,13//4),n))
verify(p)
```

A dense tiled product can be checked from the command line without materializing its billion entries.

```sh
julia --project=. bin/int2lean.jl check examples/tiled.toml DenseProduct.lean
```

### Version 0.4 replay measurements

A 16,384-dimensional symmetric tridiagonal pencil took **2.24 s** to verify that its 8,192nd eigenvalue lies in **[0,2]**. The first 8,192 diagonal entries of `A` equal 8, the rest equal 2, every adjacent coupling equals 1, and `B = 2I`. The generated module was **1,650 bytes**. The proof checks the effect of every coupling through a shared row bound and combines two counts. A separate 16,384-dimensional diagonal pencil with independently varying entries took **2.29 s**. These are fresh-process, single-run measurements on the host described below. The [indexed example](examples/indexed_eigen.jl) includes both claims. A second tridiagonal family has uncertain diagonal and adjacent entries and verifies the narrower interval **[1.499999, 1.500001]** for the same index. Its module is 2,183 bytes. At order **50,000**, the same family certifies rank **25,000** in the same interval. Its certificate was **2,194 bytes**. Julia generated it in 2.510 s and Lean replayed it in **2.835 s** in one run. Reproduce it with `julia --project=. benchmark/scaling.jl indexed-tridiagonal 50000`.

The following comparison uses the same submitted inputs and bounds with the v0.3 and v0.4 emitters. Each time is the median of three fresh `lake env lean -DwarningAsError=true` processes, alternating replay order with prebuilt dependencies. Source sizes count the entire generated module. Recreate the inputs with `julia --project=. benchmark/replay_inputs.jl /tmp/int2lean-claims`. [Benchmark inputs](benchmark/replay_inputs.jl)

| Claim | v0.3 bytes | v0.4 bytes | v0.3 replay | v0.4 replay |
|---|---:|---:|---:|---:|
| Signed point product (12 × 16 by 16 × 10) | 35,824 | 2,755 | 14.71 s | 2.19 s |
| Induced 2-norm, bidiagonal (16,384) | 104,161 | 731 | 5.26 s | 1.97 s |
| Induced 2-norm, interval diagonal (16,384) | 65,192 | 597 | 4.55 s | 2.17 s |
| Frobenius norm, bidiagonal (16,384) | 87,565 | 12,604 | 4.89 s | 2.28 s |
| Entrywise 1-norm, tiled intervals (256 × 256) | 31,454 | 3,602 | 3.02 s | 2.08 s |
| Tight induced 2-norm, Gram/LDL fallback (2 × 2) | 19,248 | 19,248 | 3.33 s | 3.10 s |

### Earlier release measurements

These are successful end-to-end checks on an AMD Ryzen 7 H 255 Linux host, with two CPU cores available to the process, one Julia thread, and prebuilt Lean dependencies. Each replay starts a fresh Lake/Lean process and checks a generated module. The times include Lean startup and imports. They exclude Julia generation, dependency downloads, and the initial library build. Each row is one measured run. The following measurements are from version 0.2.

| Claim | Matrix order | Generated Lean source | Kernel replay |
|---|---:|---:|---:|
| Sparse addition, irregular intersecting supports | 20,000 | 336,269 bytes | 2.18 s |
| Sparse subtraction, irregular intersecting supports | 20,000 | 336,299 bytes | 2.09 s |
| Dense product, constant interval families | 50,000 | 971 bytes | 2.41 s |
| Dense product, nonconstant 2×2 interval tiles | 32,768 | 36,571 bytes | 4.06 s |
| Sparse product of two weighted bidiagonal matrices | 32,768 | 38,158 bytes | 3.49 s |
| Sparse spectral enclosure, 200,000 stored entries with irregular column positions | 50,000 | 600,935 bytes | 1.91 s |
| Right quotient by a nonconstant diagonal divisor | 10,000 | 36,686 bytes | 2.89 s |
| Right quotient by an uncertain, nondiagonal divisor | 16,384 | 56,920 bytes | 4.52 s |

Version 0.3 recorded the following end-to-end measurements, including the check of each theorem's transitive axioms. The Julia times include generating the proof in a process after loading the library.

| Operation and input | Matrix order | Source bytes | Julia generation | Lean replay |
|---|---:|---:|---:|---:|
| Frobenius norm, independent entries in [3,4] | 50,000 | 1,579 | 0.25 s | 2.04 s |
| Induced 2-norm, diagonal entries in [2,3] | 16,384 | 65,192 | 0.47 s | 5.85 s |
| Determinant, unit upper bidiagonal | 32,768 | 7,501 | 0.98 s | 2.27 s |
| Trace, same upper bidiagonal | 32,768 | 7,641 | 0.29 s | 2.53 s |

Run these with benchmark names `frobenius`, `spectral-norm`, `det`, or `trace`. The first case represents 2.5 billion independently variable entries by one interval and two dimensions.

To reproduce a case, run `julia --project=. benchmark/scaling.jl irregular-eigen 50000`. The [benchmark script](benchmark/scaling.jl) prints source bytes, Julia generation time, and kernel replay time. The other case names are `sparse-add`, `sparse-sub`, `dense-product`, `tiled-product`, `sparse-product`, `diagonal-quotient`, and `interval-quotient`.

Dimension alone is a poor cost predictor. A dense matrix with unrelated coefficients requires reading its entire input. For general products, time and proof size depend on the number of distinct interacting blocks. In the worst case the block product can still require cubic work. Arbitrary dense 50,000×50,000 products with unrelated coefficients have **not** been benchmarked. Use `proof_info(p)` to inspect the actual artifact.

## How verification works

- **Entrywise operations.** The palette checker collects distinct triples of left interval, right interval, and submitted interval. Lean checks the rational endpoint inequalities once per triple. A packed table selects the proved triple at each position. The sparse form stores exceptions to a default triple.
- **Dense point products.** Julia clears common denominators, chooses a radix strictly larger than every possible signed coefficient error, and packs each row into an integer. Lean checks the size bound and each row identity. Uniqueness of the bounded digits proves every entry of the product. For longer inputs, separate row declarations use Horner evaluation and shared repeated rows. The cost of large-integer arithmetic grows with row length.
- **Interval products.** Julia recursively partitions matrices into four rectangular blocks. It represents equal submatrices once, skips zero products, reuses previously proved block operations, and emits a separate final inclusion proof against the caller's answer. A uniform block pair needs one scalar product certificate and its inner dimension. The Lean lemmas also cover odd dimensions and rectangular splits.
- **Norms and sums.** Frobenius norms and entrywise sums use one checked contribution per distinct block. For the induced 2-norm of a narrow band matrix, one absolute cap per offset bounds the row and column sums. A lower bound can use a single witnessed entry. Tighter requested bounds retain the Gram/LDL fallback.
- **Sparse spectra.** Julia groups rows by their interval coefficients and supplied bounds. Rows with matching numerical evidence can share a proof even when their column positions differ. Lean uses literal position data to define the matrix and a general theorem showing that relocating the coefficients preserves the row bound.
- **Right quotients.** A diagonal divisor needs scalar reciprocal checks and a proof that every admissible diagonal entry is nonzero. For general structured divisors, Julia prepares bounds on the residuals, and Lean uses a preproved column-norm estimate. The preconditioner, center, and residual calculations are all checked against the matrix definitions.
- **Trust and failure.** Lean checks rational arithmetic and instantiates proved lemmas. The emitted proofs use kernel reduction, with no `native_decide` or Julia-provided axioms. Each module uses `#int2lean_check result` to reject any transitive axiom outside `propext`, `Classical.choice`, and `Quot.sound`. It also prints the resulting list. The tested final theorems depend on `propext`, `Classical.choice`, and `Quot.sound`. A claim is verified only after successful replay. A failed sufficient test leaves the supplied conclusion unproved. The exporter never relaxes an output interval to obtain a success.

Lean performs exact rational comparisons and typechecks the proof terms. Elementary-function and calculus certificates also use LeanCert's checked rational evaluators during replay. The block linear-algebra paths precompute numeric witnesses in Julia. It can certify a product of 50,000-dimensional constant interval matrices by applying one general dot-product bound with inner dimension 50,000. A different heuristic or external interval solver can produce the enclosure without changing the Lean lemmas.

The theorem concerns the exact data serialized into the Lean module. The external solver is free to use floating point. Pass its outward-rounded endpoints as stored. Floating-point endpoints and point entries are translated to their exact stored binary rationals. A rounded point product from BLAS may need outward bounds before it can pass replay. To state the mathematical number one tenth in Julia, use `1//10`. All interval endpoints must be finite and ordered.

### Supplying a residual certificate

For a proposed enclosure of A B⁻¹, supply a point right preconditioner R, a point center X, and a rational error radius r. The checker proves an upper bound q on the column 1-norm of I−BR with q < 1. It checks that each entry of AR−XBR has absolute value at most r(1−q), and that X plus the entrywise error interval fits the submitted output. These inequalities prove both regularity and the quotient bound.

```julia
using LinearAlgebra
identity = Diagonal(ones(Int,n))
witness = ResidualCertificate(identity,identity,1//100)
p = quotient_proof(identity,divisor,external_inverse_enclosure; certificate=witness)
verify(p)
```

The [complete 10,000-dimensional example](examples/scalable.jl) defines the divisor and the external enclosure and checks the proof. Supplying the witness lets an existing solver choose R and X. With no witness, the residual path uses the exact inverse of the midpoint for matrices of order at most 32. On larger matrices it tries a diagonal preconditioner from the midpoint diagonal of B, the supplied output midpoint as X, and a radius admitted by that output. A zero diagonal midpoint or an insufficient contraction returns `ProofWitnessUnavailable`. A tighter or row-dependent result may require a different witness or the small dense checker.

## API and file formats

- `formalize(op,A[,B];result,name,certificate,backend)` builds a `Formalization`. Its fields are `operation`, `result`, and `source`. A result matrix supports normal Julia indexing, including when it is stored as a compressed view.
- `backend=:auto` selects a checker by operation, storage, and size. `:quad` selects the structured routes, `:palette` selects entrywise addition or subtraction, and `:dense` selects the original explicit dense checker. Use `backend=:radix` to require the exact packed point-product checker. The dense checker can accept external term-by-term witnesses. A scalar global spectral interval and a `ResidualCertificate` use structured verification.
- `proof_info(p)` reports the checker, output shape, source bytes, and number of private theorem declarations. `write_lean(path,p)` emits a module. `verify(p; lake="lake",project=...)` runs the pinned kernel check. Pass a vector of proofs to either function to share one module and one Lean startup. Batch entries have separate namespaces.
- `read_claim(path)` or `read_claim(io)` reads a TOML claim, including scalar, vector, matrix, expression, and calculus claims. All supported operation IDs can be listed with `operations()` or the CLI. Supported matrix formats are `dense`, `sparse`, `diagonal`, `symmetric_tridiagonal`, `uniform`, `tiled`, and `background`. Spectral results use `ranges` or a single `interval`. Endpoints accept integers, quoted rationals such as `"-1/16"`, and tagged binary64 bit patterns.
- The explicit dense product accepts a term witness array of shape `(m,p,n)`. The dense right quotient accepts a named tuple with fields `R,X,C,ct,ar,at,xc,xt,e,w,d,r` for the preconditioner, center, three intermediate products with their terms, the residual, the absolute majorant, the positive margin, and row radii. The 2×2 isolation checker accepts four five-interval determinant witnesses at the supplied endpoints.

```sh
julia --project=. bin/int2lean.jl inspect examples/tiled.toml
julia --project=. bin/int2lean.jl emit examples/product.toml Product.lean
julia --project=. bin/int2lean.jl replay Product.lean
julia --project=. bin/int2lean.jl check examples/quotient.toml Quotient.lean
```

`emit` writes source. `check` saves its optional output file after a successful replay. The CLI returns a nonzero status on malformed input or a rejected proof.

## Library layout

| Location | Responsibility |
|---|---|
| `interop/intlab/`, `interop/kv/` | MATLAB/Octave and C++ writers for exact interval data |
| `src/dispatch.jl`, `src/interface.jl` | Julia dispatch, external data adapters, and TOML claims |
| `src/quadtree.jl`, `src/palette.jl` | Interned block representations, common subproofs, sparse selectors |
| `src/reductions.jl`, `src/operator_norm.jl`, `src/determinant.jl`, `src/positivity.jl` | Operation-specific witness construction |
| `src/indexed_eigen.jl`, `src/indexed_diagonal.jl` | Dense signed factors, sparse layout recognition and compressed rank counts |
| `src/radix_product.jl`, `src/band_norm.jl` | Packed integer products and banded norm witnesses |
| `src/entrywise.jl`, `src/geometry.jl`, `src/complex.jl`, `src/expressions.jl` | Scalar, elementwise and analytic claims |
| `Int2Lean/` | Lean lemmas on Mathlib objects, interval soundness and transitive axiom checks |

## Examples and tests

- [Worked examples in Julia](examples/basics.jl) cover matrices, norms, complex spectra and calculus. [TOML norm](examples/norm.toml) and [TOML derivative](examples/derivative.toml) are ready for the CLI.
- [Mathlib consumer example](examples/MathlibClient.lean) uses a compiled certificate module. Run `julia --project=. examples/mathlib.jl`.


- [Small interval-arithmetic examples](examples/generate.jl) produce sums, differences, products, right quotients, row spectral enclosures, and separated eigenvalue pairs using IntervalArithmetic.jl.
- [Scalable Julia example](examples/scalable.jl) combines three proofs in one replay. [Dense tiled TOML input](examples/tiled.toml) and [interval inverse TOML input](examples/quotient.toml) exercise the same public CLI.
- Run `julia --project=. -e 'using Pkg; Pkg.test()'` after `lake build`. Tests include incorrect result endpoints, singular divisors, insufficient residual radii, malformed input, and Lean coordinate checks against the original sparse data.
