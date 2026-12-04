# Intval2Lean

<a id="benefits"></a>Intval2Lean is a Julia library that takes the inputs and proposed result of a verified numerical computation and writes a `.lean` file containing **the corresponding theorem and proof**. The **Lean 4 kernel** checks that the result follows from the inputs, so you can <ins>reuse the theorem as a lemma</ins> without trusting the verified computation library (e.g., INTLAB, kv, IntervalArithmetic.jl or GNU Octave’s interval package).

## Getting started

Install **Julia 1.10 or later in the 1.x series** and [Elan](https://github.com/leanprover/elan). The repository pins Lean, Mathlib and LeanCert.

```sh
gh repo clone ryendo/Intval2Lean
cd Intval2Lean
julia --project=. -e 'using Pkg; Pkg.instantiate()'
lake exe cache get
lake build
```

**Verify your first certificate.** From the repository root, run the checker on the supplied interval matrix product. It saves the proof as `SquareProduct.lean`. [Example input](examples/square-product.toml)

```console
$ julia --project=. bin/intval2lean.jl check examples/square-product.toml SquareProduct.lean
'Intval2Lean.Generated.Case_SquareProduct.result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The output lists the theorem’s axiom dependencies. The audit permits only the three shown above. [Axiom audit](Intval2Lean/Audit.lean)

Use `verify(proofs)` to check a batch, or `with_verifier() do session` and `verify(session,p)` as results arrive. Across **102 certificates covering all 92 operation IDs**, separate Lean invocations took **196.73 s**, a session that reused imports took **67.11 s**, and a single batch took **14.31 s**. Lean kernel-checks every proof and audits the axiom dependencies of each certificate’s `result`. [Session usage, timings and statement checks](docs/benchmarks.md#repeated-checks-across-the-operation-registry)

<details>
<summary>Migrating from Int2Lean</summary>

Update Julia and Lean imports to `Intval2Lean` and regenerate certificates, or replay archived files at [the pre-rename revision](https://github.com/ryendo/Intval2Lean/tree/1f7a40e0eef857284e4cebcb52479abe51d4e187).

</details>

## Example Usage: Verify an interval matrix product

Let $A$, $B$ and $C$ be $2\times2$ interval matrices. Write $X\in A$ when the real matrix $X$ satisfies $X_{ij}\in A_{ij}$ for every $i,j$. IntervalArithmetic.jl proposes $C$. **Intval2Lean proves that $C$ encloses every product $XY$** with $X\in A$ and $Y\in B$.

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

The **complete Lean file** below uses `grid d o` for a matrix with diagonal `d` and off-diagonal `o`. It gives names to repeated intervals and preserves every endpoint and witness in Julia’s output. [Original generated file](examples/SquareProduct.lean)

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

**Reuse the theorem.** In a downstream proof, `result X Y` gives the enclosure directly. [Reusing a certificate in Mathlib](examples/mathlib.jl)

## Why checking in the Lean kernel can be fast

Each operation uses a proof designed for **fast verification by the Lean kernel**. For example, an interval matrix product can use bounds on individual dot products, monotonicity for nonnegative entries, or one proof for a repeating block. Julia prepares the witnesses. The kernel checks exact endpoint inequalities and the application of a previously proved matrix lemma.

- **Keep a dense enclosure as a matrix expression.** For random dense inputs, `center_radius_product(A,B)` gives each output entry its own rational bounds. The kernel applies the following theorem once. Its conclusion contains four unevaluated matrix products. Julia’s `p.result[i,j]` evaluates one entry when needed. [Center–radius design and measurements](docs/dense-products.md)

  ```lean
  theorem result (X : Family inputA) (Y : Family inputB) :
      Encloses (productBox coverA coverB) (X.val * Y.val) :=
    enclosed coverA coverB X Y
  ```

- **Check a supplied numerical product a row at a time.** For explicit bounds, `product_proof(A,B,C; backend=:packed)` packs the columns into signed integer digits. Julia packs each row of right-hand endpoints and also packs their entrywise negative parts. Lean checks these data and compares both endpoints of each output entry using guarded digits. The size of the integers grows with the number of columns. [Signed interval packing](Intval2Lean/PackedInterval.lean)

- **Precompute the witness for each dot product.** Julia supplies all eight term intervals for the $2\times2$ example. To prove `endpoints`, the kernel reduces their rational inequalities and the four sum enclosures to `true`. The precompiled lemma `enclosed_mul` then gives the claim for every admissible pair of real matrices. [Dot-product lemma](Intval2Lean/Matrix.lean)

  ```lean
  private theorem endpoints : DotOK inputA inputB output termBounds :=
    of_decide_eq_true (by decide +kernel)

  example : ∀ (X : Family inputA) (Y : Family inputB),
      Encloses output (X.val * Y.val) :=
    fun X Y => enclosed_mul termBounds endpoints X Y
  ```

- **Use monotonicity for nonnegative dense inputs.** Once Lean checks $A^-_{ik},B^-_{kj}\geq 0$, the lower and upper endpoint matrices suffice. It checks $C^-\le A^- B^-$ and $A^+ B^+\le C^+$ entrywise. No per-term interval has to be written into this certificate. [Nonnegative product lemma](Intval2Lean/NonnegativeProduct.lean)

  ```lean
  NonnegativeProduct.enclosed (by decide +kernel) (by decide +kernel) (by decide +kernel) X Y
  ```

- **Share one proof across a uniform block.** Suppose every entry of two $10{,}000\times10{,}000$ matrices lies in $[1,2]$ and $[2,3]$, respectively. The first endpoint proof below bounds a single product by $[2,6]$. The second checks that multiplying those bounds by $10{,}000$ gives $[20{,}000,60{,}000]$. The same two proofs cover all $10^8$ output entries. [Uniform-block lemma](Intval2Lean/Quad.lean)

  ```lean
  mul_fill ⟨1, 2⟩ ⟨2, 3⟩ ⟨2, 6⟩ ⟨20000, 60000⟩
    (by decide +kernel) (by decide +kernel)
  ```

- **Check one period of a tiled product.** If the inner dimension contains $r$ copies of the same tile, each term enclosure $T_{ijk}$ occurs $r$ times in the bound for an output entry. Lean checks the following inequalities for each tile position and uses the theorem `TiledProduct.enclosed` to extend them to the full matrix. Individual real entries may vary independently at every occurrence. [Periodic sum and product proof](Intval2Lean/TiledProduct.lean)

  ```math
  C^-_{ij} \le r\sum_k T^-_{ijk},\qquad r\sum_k T^+_{ijk} \le C^+_{ij}.
  ```

  ```lean
  enclosed (c:=tileC) termBounds (by decide +kernel) X Y
  ```

- **Pack exact integer rows.** In base $20$, the rows $(2,1)$ and $(1,-1)$ of the right factor have scores $22$ and $-19$. For the left row $(1,-2)$, Lean checks $22-2(-19)=60$, the score of the proposed row $(0,3)$. The digit bounds give $2\cdot3\cdot2+7=19<20$, so agreement of the row scores proves entrywise equality. The six proof arguments check the base bound, the three entry bounds, the right-hand scores and the row identities. [Packing lemma](Intval2Lean/RadixProduct.lean)

  ```lean
  exact_mul lhs rhs answer scores 20 3 2 7
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  ```

  For a $12\times16$ by $16\times10$ point product, the v0.3 certificate took **14.71 s** to check (35,824 bytes) and the v0.4 packed certificate took **2.19 s** (2,755 bytes). These are medians of three fresh Lean processes with dependencies prebuilt, excluding Julia generation. [Benchmark inputs and timings](docs/guide.md#version-04-replay-measurements)

### Interval matrix product benchmarks

| Input structure | Order of each factor | Proof file size | Lean verification |
|---|---:|---:|---:|
| Dense interval entries from the Julia example | 2 | 2,287 B | **1.74 s** |
| Dense nonnegative intervals with varying endpoints | 6 | 2,131 B | **2.01 s** |
| Independently sampled signed intervals, all 64 submitted bounds | 8 | 7,743 B | **1.91 s** |
| Periodic $2\times2$ tiles | 32,768 | 1,105 B | **1.65 s** |
| One interval per factor, repeated at every entry | 50,000 | 948 B | **1.76 s** |

For **independently sampled binary64 intervals**, Lean verified all 4,096 numerical bounds from Julia’s `C = A * B` at order **64 in 17.95 s**, and all 16,384 at order **128 in 80.13 s**. At order **10,000**, it checked a **structured** enclosure for all $10^8$ entries in **55.07 s**. The latter conclusion gives each bound as an exact expression in the original endpoints. [Theorems, measurements and memory use](docs/dense-products.md#measurements)

For the uniform case, $X_{ij}\in[-1,2]$ and $Y_{ij}\in[3,4]$ give $(XY)_{ij}\in[-200{,}000,400{,}000]$. The two large cases compress repeated **interval bounds**. Their times depend on that structure. [Inputs, timing protocol and reproduction command](docs/benchmarks.md)

## Scope and verification

**Every input in the supplied boxes satisfies the stated conclusion.** Write $X\in A$ for entrywise membership. Timings use fresh Lean processes on one logical CPU with dependencies prebuilt. The random order-128 product reports a single run. Other times are medians of three runs. They include startup, imports and the axiom audit. Timing starts after Julia writes the certificate.

| Feature | What Lean proves | Example calculation (Lean verification time) |
|---|---|---|
| [**Interval geometry**](docs/operations.md#interval-geometry) | $K=I\cap J$, $H=\mathrm{hull}(I,J)$, or $I=I_L\cup I_R$ for midpoint bisection. | Intersect $[-2,3]$ and $[1,4]$ — **1.65 s** |
| [**Scalar and entrywise arithmetic**](docs/operations.md#scalar-functions-and-entrywise-maps) | $f(x)\in J$ on the certified domain. Entrywise, $f(X_{ij})\in C_{ij}$. For a complex result $w$, $\Re w\in I_r$ and $\Im w\in I_i$. | Bound $\sin x$ on $[-10,10]$ — **2.44 s**<br>Square each entry of a uniform interval matrix (order 50,000) — **1.96 s** |
| [**Matrix and vector arithmetic**](docs/operations.md#vector-and-matrix-operations) | $X+Y\in C$, $X-Y\in C$, $XY\in C$, $X^\mathsf{T}\in C$, $Xv\in C$, $uv^\mathsf{T}\in C$, or $u^\mathsf{T}v\in J$. | Multiply two independently sampled $128\times128$ interval matrices and verify all 16,384 numerical output intervals — **80.13 s**. [Random dense products](docs/dense-products.md#measurements) |
| [**Norms, reductions and determinants**](docs/operations.md#norms-reductions-and-determinants) | $q(X)\in J$ for $q(X)=\lVert X\rVert_F$, $\lVert X\rVert_{p\to p}$ ($p=1,2,\infty$), $\sum_{i,j}X_{ij}$, $\mathrm{tr}(X)$, or $\det X$. | Bound the Frobenius norm of a uniform interval matrix (order 50,000) — **2.19 s**<br>Compute a bidiagonal determinant (order 32,768) — **2.30 s** |
| [**Linear solves, inverses and right quotients**](docs/operations.md#linear-solves-inverses-and-right-quotients) | $\det X\ne0$ and $X^{-1}Y\in C$ for a solve, or $X^{-1}\in C$ for an inverse. For a right quotient, $\det Y\ne0$ and $XY^{-1}\in C$. Condition bounds certify $\kappa_p(X)=\lVert X\rVert_{p\to p}\lVert X^{-1}\rVert_{p\to p}\in J$. | Invert a diagonal matrix (order 16,384) — **2.27 s**<br>Bound a right quotient with an interval bidiagonal divisor (order 16,384) — **5.61 s** |
| [**Definiteness and spectra**](docs/guide.md#matrix-arithmetic-and-spectral-guarantees) | For symmetric $X$, $X\succeq0$ or $X\succ0$. Real and complex spectral enclosures give $\sigma_{\mathbb R}(X)\subseteq\bigcup_i J_i$ or $\sigma_{\mathbb C}(X)\subseteq R$. The $2\times2$ isolation checker proves $\lambda_1\in J_1$, $\lambda_2\in J_2$, and $\lambda_1<\lambda_2$. | Prove an interval diagonal matrix is positive definite (order 50,000) — **2.46 s**<br>Bound the real eigenvalues of a sparse matrix (order 50,000) — **1.99 s** |
| [**Numbered eigenvalues**](docs/operations.md#numbered-eigenvalues) | For symmetric $X,Y$, $Y\succ0$ and $\ell\le\lambda_k(X,Y)\le u$, where the roots of $\det(X-tY)=0$ are sorted with multiplicity. The ordinary case uses $Y=I$. | Bound the 25,000th eigenvalue of a tridiagonal pencil (order 50,000) — **2.18 s** |
| [**Expressions and calculus**](docs/operations.md#expressions-and-calculus) | $f(x)\in J$, $\partial_j f_i(x)\in C_{ij}$, $\int_a^b f(t)\,dt\in J$, or $\exists!\,x\in J,\ f(x)=0$. | Bound all 16 entries of a $4\times4$ Jacobian — **2.64 s**<br>Bound $\int_0^1 x^2\,dx$ using 16 subintervals — **2.98 s** |

**Computing environment.** AMD Ryzen 7 H 255, Ubuntu 26.04 LTS (x86-64), Julia 1.10.14 and Lean 4.33.1. Each checker used one logical CPU, one worker and prebuilt dependencies.

[Full benchmarks and reproducible inputs](docs/benchmarks.md) · [Operation reference](docs/operations.md) · [Slides (PDF)](docs/slides/intval2lean.pdf)

## License

Copyright © 2026 Ryoki Endo. Intval2Lean’s Julia code, Lean formalizations, examples and documentation are licensed under the [Apache License 2.0](LICENSE).
