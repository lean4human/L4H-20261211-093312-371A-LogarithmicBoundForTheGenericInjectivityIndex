import Words

open Matrix
open Filter
open scoped Topology Matrix.Norms.Elementwise

namespace GenericIndex

def liftTop {m r : Type*} (A : Matrix m m ℂ) : Matrix (m ⊕ r) (m ⊕ r) ℂ :=
  Matrix.fromBlocks A 0 0 0

def pair {R : Type*} (A B : R) : Bool → R
  | false => A
  | true => B

theorem continuous_fromBlocks {m n r s X : Type*} [TopologicalSpace X]
    (A : X → Matrix m n ℂ) (B : X → Matrix m s ℂ) (C : X → Matrix r n ℂ)
    (D : X → Matrix r s ℂ) (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) (hD : Continuous D) :
    Continuous (fun t => Matrix.fromBlocks (A t) (B t) (C t) (D t)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact (continuous_apply j).comp ((continuous_apply i).comp hA)
    | inr j => exact (continuous_apply j).comp ((continuous_apply i).comp hB)
  | inr i =>
    cases j with
    | inl j => exact (continuous_apply j).comp ((continuous_apply i).comp hC)
    | inr j => exact (continuous_apply j).comp ((continuous_apply i).comp hD)

private theorem block_sub {m n r s : Type*}
    (A A' : Matrix m n ℂ) (B B' : Matrix m s ℂ)
    (C C' : Matrix r n ℂ) (D D' : Matrix r s ℂ) :
    Matrix.fromBlocks A B C D - Matrix.fromBlocks A' B' C' D' =
      Matrix.fromBlocks (A-A') (B-B') (C-C') (D-D') := by
  ext (i | i) (j | j) <;> rfl

theorem sandwich_top {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]
    (A : Matrix m m ℂ) (M : Matrix (m ⊕ r) (m ⊕ r) ℂ) :
    liftTop A * M * liftTop A = liftTop (A * M.toBlocks₁₁ * A) := by
  nth_rw 1 [← M.fromBlocks_toBlocks]
  simp [liftTop, Matrix.fromBlocks_multiply]

theorem block_generation {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]
    (A B : Matrix m m ℂ) (U : Matrix m r ℂ) (V : Matrix r m ℂ)
    (L : Matrix r m ℂ) (R : Matrix m r ℂ)
    (ha : IsUnit A.det) (hl : L * U = 1) (hr : V * R = 1) (k : ℕ)
    (hT : ∀ X : Matrix m m ℂ, liftTop (r := r) X ∈
      WordSpan (pair (liftTop (r := r) A) (Matrix.fromBlocks B U V 0)) k) :
    WordSpan (pair (liftTop (r := r) A) (Matrix.fromBlocks B U V 0)) (k + 2) = ⊤ := by
  let G := pair (liftTop (r := r) A) (Matrix.fromBlocks B U V 0)
  let W := WordSpan G (k + 2)
  have hs (X : Matrix m m ℂ) (i j : Bool) :
      G i * liftTop (r := r) X * G j ∈ W :=
    wordSpan_sandwich G (hT X) i j
  have h11 (X : Matrix m m ℂ) : liftTop (r := r) X ∈ W := by
    have h := hs (A⁻¹ * X * A⁻¹) false false
    change liftTop (r := r) A * liftTop (A⁻¹ * X * A⁻¹) * liftTop A ∈ W at h
    have h' : liftTop (r := r) (A * (A⁻¹ * X * A⁻¹) * A) ∈ W := by
      simpa [liftTop, Matrix.fromBlocks_multiply] using h
    have he : A * (A⁻¹ * X * A⁻¹) * A = X := by
      rw [← Matrix.mul_assoc A (A⁻¹ * X) A⁻¹, ← Matrix.mul_assoc A A⁻¹ X,
        Matrix.mul_nonsing_inv A ha, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul A ha, Matrix.mul_one]
    rwa [he] at h'
  have h12 (Y : Matrix m r ℂ) : Matrix.fromBlocks 0 Y 0 0 ∈ W := by
    let X := A⁻¹ * Y * L
    have h := hs X false true
    change liftTop (r := r) A * liftTop X * Matrix.fromBlocks B U V 0 ∈ W at h
    have h' : Matrix.fromBlocks (A * X * B) (A * X * U) 0 0 ∈ W := by
      simpa [liftTop, Matrix.fromBlocks_multiply] using h
    have hz := W.sub_mem h' (h11 (A * X * B))
    have he : A * X * U = Y := by
      dsimp [X]
      rw [← Matrix.mul_assoc A (A⁻¹ * Y) L, ← Matrix.mul_assoc A A⁻¹ Y,
        Matrix.mul_nonsing_inv A ha, Matrix.one_mul, Matrix.mul_assoc, hl, Matrix.mul_one]
    simpa [liftTop, block_sub, he] using hz
  have h21 (Y : Matrix r m ℂ) : Matrix.fromBlocks 0 0 Y 0 ∈ W := by
    let X := R * Y * A⁻¹
    have h := hs X true false
    change Matrix.fromBlocks B U V 0 * liftTop X * liftTop A ∈ W at h
    have h' : Matrix.fromBlocks (B * X * A) 0 (V * X * A) 0 ∈ W := by
      simpa [liftTop, Matrix.fromBlocks_multiply] using h
    have hz := W.sub_mem h' (h11 (B * X * A))
    have he : V * X * A = Y := by
      dsimp [X]
      rw [← Matrix.mul_assoc V (R * Y) A⁻¹, ← Matrix.mul_assoc V R Y, hr, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul A ha, Matrix.mul_one]
    simpa [liftTop, block_sub, he] using hz
  have h22 (Y : Matrix r r ℂ) : Matrix.fromBlocks 0 0 0 Y ∈ W := by
    let X := R * Y * L
    have h := hs X true true
    change Matrix.fromBlocks B U V 0 * liftTop X * Matrix.fromBlocks B U V 0 ∈ W at h
    have h' : Matrix.fromBlocks (B * X * B) (B * X * U) (V * X * B) (V * X * U) ∈ W := by
      simpa [liftTop, Matrix.fromBlocks_multiply] using h
    have hz := W.sub_mem (W.sub_mem (W.sub_mem h' (h11 (B * X * B)))
      (h12 (B * X * U))) (h21 (V * X * B))
    have he : V * X * U = Y := by
      dsimp [X]
      rw [← Matrix.mul_assoc V (R * Y) L, ← Matrix.mul_assoc V R Y, hr, Matrix.one_mul, Matrix.mul_assoc, hl, Matrix.mul_one]
    simpa [liftTop, block_sub, he] using hz
  apply top_unique
  intro M _
  change M ∈ W
  rw [← M.fromBlocks_toBlocks]
  simpa [liftTop, Matrix.fromBlocks_add] using
    W.add_mem (W.add_mem (W.add_mem (h11 M.toBlocks₁₁) (h12 M.toBlocks₁₂))
      (h21 M.toBlocks₂₁)) (h22 M.toBlocks₂₂)

end GenericIndex
