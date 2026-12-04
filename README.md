# Intval2Lean

Intval2Lean is a Julia library that formalizes mathematical claims obtained from verified numerical computations and proves them again in Lean 4. It takes the inputs and result of a numerical operation and writes a `.lean` file containing the corresponding theorem and its proof.

<a id="benefits"></a>

**The checked theorem can be reused as a lemma in other Lean proofs.** Its validity is **independent of the numerical library’s correctness**.

## Getting started

Install Julia 1.10 or later in the 1.x series and [Elan](https://github.com/leanprover/elan). The repository pins Lean, Mathlib and LeanCert.

```sh
gh repo clone ryendo/Intval2Lean
cd Intval2Lean
julia --project=. -e 'using Pkg; Pkg.instantiate()'
lake exe cache get
lake build
```

From the repository root, verify the [square matrix product](examples/square-product.toml) and save its Lean proof.

```console
$ julia --project=. bin/intval2lean.jl check examples/square-product.toml SquareProduct.lean
'Intval2Lean.Generated.Case_SquareProduct.result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The output lists the theorem’s axiom dependencies. The audit permits only the three shown above. [Axiom audit](Intval2Lean/Audit.lean)

<details>
<summary>Migrating from Int2Lean</summary>

Update Julia and Lean imports to `Intval2Lean` and regenerate certificates, or replay archived files at [the pre-rename revision](https://github.com/ryendo/Intval2Lean/tree/1f7a40e0eef857284e4cebcb52479abe51d4e187).

</details>

## Example Usage: Verify an interval matrix product

Start Julia with `julia --project=.` from the repository root. Each `interval(lo, hi)` below defines one matrix entry. With $h=1/1024$, the widest input interval has width $6h<0.006$. IntervalArithmetic.jl computes the product, then `verify` runs Lean on the proposed enclosure.

```julia
using IntervalArithmetic, Intval2Lean

h = 1/1024
r = h/4
A = [interval(1.25-r, 1.25+r) interval(0.25-r, 0.25+r);
     interval(0.25-r, 0.25+r) interval(1.25-r, 1.25+r)]
B = [interval(-3*h, 3*h) interval(-h, h);
     interval(-h, h)     interval(-3*h, 3*h)]
C = A * B
p = product_proof(A, B, C; name="SquareProduct")
verify(p)
write_lean("SquareProduct.lean", p)
```

Each entry of $B$ is centered at zero. For the top-left entry of $AB$, its two terms have absolute values bounded by $(1.25+r)\,3h$ and $(0.25+r)\,h$. Their sum is at most $d=(4+h)h$ in absolute value because $r=h/4$. For the off-diagonal entries the analogous bound is $e=(2+h)h$. The resulting enclosure is

```math
C=\begin{pmatrix}
{[-d,d]} & {[-e,e]} \\
{[-e,e]} & {[-d,d]}
\end{pmatrix},\qquad
d=\frac{4097}{1048576},\quad e=\frac{2049}{1048576}.
```

The widest output interval has width $2d<0.00782$. The [TOML input and result](examples/square-product.toml) reproduce the same Lean file.

### The generated proof file

`SquareProduct.lean` records eight scalar product bounds and four output intervals. Rows are split across lines below for readability. The theorem says that for every real matrix in the input family `inputA` and every real matrix in `inputB`, each entry of their product lies in the corresponding output interval. [Complete generated file](examples/SquareProduct.lean)

```lean
def output : Boxes 2 2 :=
  ![![⟨(-4097 / 1048576), (4097 / 1048576)⟩, ⟨(-2049 / 1048576), (2049 / 1048576)⟩],
    ![⟨(-2049 / 1048576), (2049 / 1048576)⟩, ⟨(-4097 / 1048576), (4097 / 1048576)⟩]]
theorem result (A : Family inputA) (B : Family inputB) :
    Encloses output (A.val * B.val) :=
  enclosed_mul termBounds (by decide +kernel) A B
#intval2lean_check result
#print axioms result
```

Compile the generated file into an importable Lean module with the following command. [Example of using a certificate in Mathlib](examples/mathlib.jl)

```sh
lake env lean -DwarningAsError=true -o SquareProduct.olean SquareProduct.lean
```

## How it works

### 1. Compute a candidate in INTLAB

This sum illustrates the three steps with a second example. In each matrix, `infsup(lo, hi)` gives one entry its lower and upper endpoints. [INTLAB interval arithmetic](https://www.tuhh.de/ti3/rump/intlab/demos/html/dintval.html)

```matlab
h = 1/1024;
r = h/2;
A = [infsup(1.5-r, 1.5+r), infsup(2.5-r, 2.5+r);
     infsup(3.5-r, 3.5+r), infsup(4.5-r, 4.5+r)];
B = [infsup(-h, h),        infsup(0.5-r, 0.5+r);
     infsup(1.5-r, 1.5+r), infsup(3-h, 3+h)];
C = A + B;
```

With $s=r+h=3h/2$, the candidate output is

```math
C=\begin{pmatrix}
{[1.5-s,1.5+s]} & {[3-h,3+h]} \\
{[5-h,5+h]} & {[7.5-s,7.5+s]}
\end{pmatrix}.
```

To export these three matrices, run `addpath('interop/intlab', 'examples'); intlab_sum('square-sum.toml');` from the repository root in MATLAB. [Runnable INTLAB example](examples/intlab_sum.m)

### 2. Translate the result into a Lean proposition

The generated file records the three interval matrices as pairs of exact rational endpoints. The proposition in the `#check` line is the **type of the generated theorem**.

```lean
def inputA : Boxes 2 2 :=
  ![![⟨(3071 / 2048), (3073 / 2048)⟩, ⟨(5119 / 2048), (5121 / 2048)⟩],
    ![⟨(7167 / 2048), (7169 / 2048)⟩, ⟨(9215 / 2048), (9217 / 2048)⟩]]
def inputB : Boxes 2 2 :=
  ![![⟨(-1 / 1024), (1 / 1024)⟩, ⟨(1023 / 2048), (1025 / 2048)⟩],
    ![⟨(3071 / 2048), (3073 / 2048)⟩, ⟨(3071 / 1024), (3073 / 1024)⟩]]
def output : Boxes 2 2 :=
  ![![⟨(3069 / 2048), (3075 / 2048)⟩, ⟨(3071 / 1024), (3073 / 1024)⟩],
    ![⟨(5119 / 1024), (5121 / 1024)⟩, ⟨(15357 / 2048), (15363 / 2048)⟩]]

#check ∀ (A : Family inputA) (B : Family inputB),
  Encloses output (A.val + B.val)
```

`Family inputA` consists of all real matrices whose entries lie in the intervals of `inputA`. The proposition says that for **every** such $A$ and $B$, each entry of their sum belongs to the corresponding interval of $C$. [Exact input and output definitions](examples/SquareSum.lean)

### 3. Generate and check the proof

Intval2Lean emits this declaration. The last line is the proof term for the matrices `A` and `B`.

```lean
theorem result (A : Family inputA) (B : Family inputB) :
    Encloses output (A.val + B.val) :=
  enclosed_add (by decide +kernel) A B
```

The lemma `enclosed_add` reduces the claim to two rational inequalities per entry. For the top-left entry, adding $[-h,h]$ to $[1.5-r,1.5+r]$ gives $[1.5-s,1.5+s]$ because $s=r+h$. The term produced by `by decide +kernel` proves all eight inequalities. **The Lean kernel checks the complete proof term** against the proposition in step 2. [Addition lemma](Intval2Lean/Matrix.lean)

<details>
<summary>The proof term printed by Lean</summary>

With `set_option pp.proofs true`, Lean prints the body of `result` as

```lean
fun A B => enclosed_add result._proof_1_1 A B
```

The generated helper `result._proof_1_1` proves the endpoint conditions for every pair of indices. Its printed body is `of_decide_eq_true (id (Eq.refl true))` because the decision procedure for these bounds reduces to `true`.

</details>

Check the exported sum and save its proof from the repository root.

```sh
julia --project=. bin/intval2lean.jl check square-sum.toml SquareSum.lean
```

## Why proof checking can be fast

- **Supply the bounds on each term of a dot product.** Julia has already chosen the two intervals for the top-left entry of the example. The two Lean examples below read them from the certificate (indices start at zero). In the product theorem, `by decide +kernel` checks the endpoint inequalities, and the precompiled lemma `enclosed_mul` lifts them to all admissible real matrices. [Dot-product checks](Intval2Lean/Matrix.lean)

  ```lean
  -- Inside the namespace of the generated SquareProduct certificate
  example : termBounds 0 0 0 = ⟨-15363 / 4194304, 15363 / 4194304⟩ := by decide +kernel
  example : termBounds 0 0 1 = ⟨-1025 / 4194304, 1025 / 4194304⟩ := by decide +kernel
  ```

- **Check a repeated interval block once.** In this product, every term of every dot product lies in $[2,6]$. Each dot product has exactly $n$ terms, so the same proof gives $[2n,6n]$ for every output entry. `UniformMatrix` stores the interval and dimensions, and the Lean lemma `mul_fill` proves the bound for the whole block. [Block product proof](Intval2Lean/Quad.lean)

  ```julia
  using Intval2Lean
  n = 10_000
  A = UniformMatrix(n, n, (1, 2))
  B = UniformMatrix(n, n, (2, 3))
  C = UniformMatrix(n, n, (2*n, 6*n))
  verify(product_proof(A, B, C))
  ```

- **Check exact integer products one row at a time.** For point inputs, the `radix` backend packs a row into an integer. Lean verifies the packed identities and checks that each digit error has magnitude below the base. Together these facts imply equality in every column. [Packing lemma](Intval2Lean/RadixProduct.lean)

  ```julia
  L = [1 -2; 3 1]
  R = [2 1; 1 -1]
  P = [0 3; 7 2]
  verify(product_proof(L, R, P; backend=:radix))
  ```

  On a recorded $12\times16$ by $16\times10$ point product, the v0.3 certificate took **14.71 s** (35,824 bytes) and the v0.4 packed certificate **2.19 s** (2,755 bytes). Times are medians of three fresh Lean processes with dependencies prebuilt, excluding Julia generation. [Benchmark inputs and timings](docs/guide.md#version-04-replay-measurements)

## Scope and verification

| Feature | What Lean proves | Details |
|---|---|---|
| Interval geometry | Endpoint bounds, exact hulls and intersections, bisections and interval relations such as containment. | [Interval operations](docs/operations.md#interval-geometry) |
| Scalar and entrywise arithmetic | Enclosures for real arithmetic, powers and elementary functions on their supported domains. Complex scalar arithmetic uses rectangular bounds. | [Scalar and entrywise operations](docs/operations.md#scalar-functions-and-entrywise-maps) |
| Matrix and vector arithmetic | Entrywise enclosures for sums, differences, products, transposes, inner and outer products, and matrix–vector products. | [Matrix operations](docs/operations.md#vector-and-matrix-operations) |
| Norms, reductions and determinants | Bounds on the Frobenius norm, induced 1-, 2- and infinity norms, sums, traces and determinants. | [Norms and reductions](docs/operations.md#vector-and-matrix-operations) |
| Linear solves, inverses and right quotients | Invertibility and enclosures for the solution, inverse or right quotient. Condition-number certificates also check bounds on both induced norms. | [Solve and inverse certificates](docs/operations.md#vector-and-matrix-operations) |
| Definiteness and spectra | Positive (semi)definiteness for symmetric members, real or complex spectral enclosures for real matrices, and separation of real eigenvalues in the supported $2\times2$ case. | [Spectral guarantees](docs/guide.md#matrix-arithmetic-and-spectral-guarantees) · [Definiteness](docs/operations.md#vector-and-matrix-operations) |
| Numbered eigenvalues | The $k$th eigenvalue in ascending order, counting multiplicity, for symmetric matrices or symmetric definite pencils. For a pencil, the certificate also proves that the mass matrix is positive definite. | [Index and inertia checks](docs/operations.md#numbered-eigenvalues) |
| Expressions and calculus | Bounds for supported expressions, polynomials, derivatives, gradients, Jacobians and definite integrals. A successful scalar root certificate proves existence and uniqueness in the supplied bracket. | [Analytic operations and domains](docs/operations.md#expressions-and-calculus) |

For a structured tridiagonal pencil of order 50,000, one v0.4 run certified $\lambda_{25000}\in[1.499999,1.500001]$. Julia generated the certificate in 2.510 s and Lean checked it in 2.835 s with prebuilt dependencies. [Matrix family and reproduction command](docs/guide.md#version-04-replay-measurements)

[Operation reference](docs/operations.md) · [Worked examples and benchmarks](docs/guide.md) · [Slides (PDF)](docs/slides/intval2lean.pdf)

## License

Copyright © 2026 Ryoki Endo. Intval2Lean’s Julia code, Lean formalizations, examples and documentation are licensed under the [Apache License 2.0](LICENSE). Third-party libraries retain their own licenses.
