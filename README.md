# Intval2Lean

<a id="benefits"></a>Intval2Lean is a Julia library that takes the inputs and proposed result of a verified numerical computation and writes a `.lean` file containing the corresponding theorem and proof. The Lean 4 kernel checks that the result follows from the inputs, so you can reuse the theorem as a lemma without trusting the verified computation library (e.g., INTLAB, kv, IntervalArithmetic.jl or GNU Octave’s interval package).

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

Let $A$, $B$ and $C$ be $2\times2$ interval matrices. Write $X\in A$ when the real matrix $X$ satisfies $X_{ij}\in A_{ij}$ for every $i,j$. IntervalArithmetic.jl proposes $C$. Intval2Lean proves that $C$ encloses **every** product of matrices from $A$ and $B$.

```math
\forall X\in A,\quad \forall Y\in B,\quad
(XY)_{ij}=\sum_{k=1}^{2}X_{ik}Y_{kj}\in C_{ij}
\quad (i,j=1,2).
```

```julia
using IntervalArithmetic, Intval2Lean

A = [interval(1.249, 1.25) interval(0.249, 0.25);
     interval(0.249, 0.25) interval(1.249, 1.25)]
B = [interval(-0.002, 0.002) interval(-0.001, 0.001);
     interval(-0.001, 0.001) interval(-0.002, 0.002)]
C = A * B
p = product_proof(A, B, C; name="SquareProduct")
verify(p)
write_lean("SquareProduct.lean", p)
```

### The generated proof file

This complete Lean file uses `grid d o` for a matrix with diagonal `d` and off-diagonal `o`. It gives names to repeated intervals and preserves every endpoint and witness in Julia’s output. [Original generated file](examples/SquareProduct.lean)

```lean
import Intval2Lean.Matrix

namespace Intval2Lean.Generated.Case_SquareProduct

private def grid (diag off : Box) : Boxes 2 2 := ![![diag, off], ![off, diag]]
private def pm (r : ℚ) : Box := ⟨-r, r⟩
-- One quarter of the binary64 endpoint written as 0.001 in Julia.
private def u : ℚ := 1152921504606847 / 2^62

def inputA :=
  grid ⟨2812497967292875 / 2^51, 5/4⟩ ⟨2242792614430507 / 2^53, 1/4⟩
def inputB := grid (pm (8*u)) (pm (4*u))
def output :=
  grid (pm (1585267068834415 / 2^59)) (pm (4035225266123965 / 2^61))

def termBounds : Terms 2 2 2 :=
  ![![![pm (10*u), pm u], ![pm (5*u), pm (2*u)]],
    ![![pm (2*u), pm (5*u)], ![pm u, pm (10*u)]]]

theorem inputA_valid : Valid inputA := by decide +kernel
theorem inputB_valid : Valid inputB := by decide +kernel

theorem result (X : Family inputA) (Y : Family inputB) :
    Encloses output (X.val * Y.val) :=
  enclosed_mul termBounds (by decide +kernel) X Y

#intval2lean_check result
#print axioms result
end Intval2Lean.Generated.Case_SquareProduct
```

## How it works

Intval2Lean automates the translation, proof generation and kernel checking in the following workflow. The external library supplies the candidate.

**1. Compute a candidate.** In MATLAB with INTLAB initialized, this script computes the same matrix product as the Julia example and exports the three interval matrices. Run it from the repository root.

```matlab
addpath('interop/intlab')
A = [infsup(1.249, 1.25), infsup(0.249, 0.25);
     infsup(0.249, 0.25), infsup(1.249, 1.25)];
B = [infsup(-0.002, 0.002), infsup(-0.001, 0.001);
     infsup(-0.001, 0.001), infsup(-0.002, 0.002)];
C = A * B;

intval2lean_write_product('square-product.toml', A, B, C, 'SquareProduct');
```

**2. Translate the claim.** Julia turns the supplied endpoints into exact rationals and constructs an interval `termBounds i j k` for each $X_{ik}Y_{kj}$. The following command writes the complete theorem and proof.

```sh
julia --project=. bin/intval2lean.jl emit square-product.toml SquareProduct.lean
```

**3. Check the proof.** Compile the generated file to check its proof in the Lean 4 kernel and make the theorem available for import.

```sh
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/SquareProduct.olean SquareProduct.lean
```

This complete Lean file imports the data and shows the proof of the product claim. `enclosed_mul` is the general lemma for Mathlib matrix multiplication. Its second argument proves that every proposed term interval contains the four endpoint products and that the sums of the lower and upper bounds fit inside the proposed output.

```lean
import SquareProduct
open Intval2Lean Intval2Lean.Generated.Case_SquareProduct

theorem square_product (X : Family inputA) (Y : Family inputB) :
    Encloses output (X.val * Y.val) :=
  enclosed_mul termBounds (by decide +kernel) X Y

#intval2lean_check square_product
```

In a downstream proof, `result X Y` gives the same enclosure directly. [Reusing a certificate in Mathlib](examples/mathlib.jl)

## Why proof checking can be fast

- **Precompute the witness for each dot product.** Julia supplies all eight term intervals for the $2\times2$ example. To prove `endpoints`, the kernel reduces their rational inequalities and the four sum enclosures to `true`. The precompiled lemma `enclosed_mul` then gives the claim for every admissible pair of real matrices. [Dot-product lemma](Intval2Lean/Matrix.lean)

  ```lean
  private theorem endpoints : DotOK inputA inputB output termBounds :=
    of_decide_eq_true (by decide +kernel)

  example : ∀ (X : Family inputA) (Y : Family inputB),
      Encloses output (X.val * Y.val) :=
    fun X Y => enclosed_mul termBounds endpoints X Y
  ```

- **Share one proof across a uniform block.** Suppose every entry of two $10{,}000\times10{,}000$ matrices lies in $[1,2]$ and $[2,3]$, respectively. The first endpoint proof below bounds a single product by $[2,6]$. The second checks that multiplying those bounds by $10{,}000$ gives $[20{,}000,60{,}000]$. The same two proofs cover all $10^8$ output entries. [Uniform-block lemma](Intval2Lean/Quad.lean)

  ```lean
  mul_fill ⟨1, 2⟩ ⟨2, 3⟩ ⟨2, 6⟩ ⟨20000, 60000⟩
    (by decide +kernel) (by decide +kernel)
  ```

- **Pack exact integer rows.** In base $20$, the rows $(2,1)$ and $(1,-1)$ of the right factor have scores $22$ and $-19$. For the left row $(1,-2)$, Lean checks $22-2(-19)=60$, the score of the proposed row $(0,3)$. The digit bounds give $2\cdot3\cdot2+7=19<20$, so agreement of the row scores proves entrywise equality. The six proof arguments check the base bound, the three entry bounds, the right-hand scores and the row identities. [Packing lemma](Intval2Lean/RadixProduct.lean)

  ```lean
  exact_mul lhs rhs answer scores 20 3 2 7
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  ```

  For a $12\times16$ by $16\times10$ point product, the v0.3 certificate took **14.71 s** to check (35,824 bytes) and the v0.4 packed certificate took **2.19 s** (2,755 bytes). These are medians of three fresh Lean processes with dependencies prebuilt, excluding Julia generation. [Benchmark inputs and timings](docs/guide.md#version-04-replay-measurements)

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
