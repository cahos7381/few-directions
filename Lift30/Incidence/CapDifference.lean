/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapLine
public import Directions.NearMinimum.ProgressionEnergy
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# A small difference set forces many points on a line
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open scoped Pointwise

variable {A : Finset ℂ} {B C K L : ℕ} {d : ℂ}

namespace LineBound

theorem iterated (ha : A.Nonempty) (hk : (A-A).card ≤ K*A.card) (m n : ℕ) :
    (m • A - n • A).card ≤ K^(m+n)*A.card := by
  have hh : (0 : ℚ≥0) < A.card := by exact_mod_cast card_pos.mpr ha
  have hd : ((A-A).card / (A.card : ℚ≥0)) ≤ K := by
    apply (div_le_iff₀ hh).mpr
    exact_mod_cast hk
  have ht := (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub ha A m n).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd _) hh.le)
  exact_mod_cast ht

/-- The `A`-indexed boxes with coordinates `xⱼ + j a` may be padded with
`(L-j) b`, for a fixed `b ∈ A`, so all coordinates lie in the same sumset.
If the boxes intersect, `A-A` contains a whole string of successive multiples. -/
theorem box_collision (ha : A.Nonempty) (hk : (A-A).card ≤ K*A.card)
    (hn : (K^(L+1))^L < A.card) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ j : ℕ, j < L → j • d ∈ A-A := by
  obtain ⟨b,hb⟩ := ha
  let U := (L+1) • A
  let f : (A × (Fin L → A)) → (Fin L → U) := fun p j =>
    ⟨(j.val • (p.1 : ℂ) + (L-j.val) • b) + (p.2 j : ℂ), by
      dsimp [U]
      rw [add_nsmul,one_smul]
      refine mem_add.mpr ⟨_,?_,_,(p.2 j).property,rfl⟩
      have h : j.val • A + (L-j.val) • A = L • A := by
        rw [← add_nsmul,Nat.add_sub_of_le j.isLt.le]
      rw [← h]
      exact mem_add.mpr ⟨_,nsmul_mem_nsmul p.1.property,_,nsmul_mem_nsmul hb,rfl⟩⟩
  have ho : ¬Function.Injective f := by
    intro hf
    have ht := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at ht
    have hu : U.card ≤ K^(L+1)*A.card := by
      simpa [U] using iterated ⟨b,hb⟩ hk (L+1) 0
    have hw := ht.trans (Nat.pow_le_pow_left hu L)
    rw [mul_pow] at hw
    exact hn.not_ge (Nat.le_of_mul_le_mul_right hw (pow_pos (card_pos.mpr ⟨b,hb⟩) _))
  rw [Function.Injective] at ho
  push Not at ho
  obtain ⟨⟨a,x⟩,⟨a',y⟩,he,hne⟩ := ho
  have eqn (j : Fin L) :
      j.val • (a : ℂ) + (L-j.val) • b + (x j : ℂ) =
      j.val • (a' : ℂ) + (L-j.val) • b + (y j : ℂ) :=
    congrArg Subtype.val (congrFun he j)
  refine ⟨(a : ℂ)-(a' : ℂ),fun hd => hne ?_,?_⟩
  · have haa := Subtype.ext (sub_eq_zero.mp hd)
    subst a'
    exact Prod.ext rfl (funext fun j => Subtype.ext (add_left_cancel (eqn j)))
  intro j hj
  let i : Fin L := ⟨j,hj⟩
  refine mem_sub.mpr ⟨_,(y i).property,_,(x i).property,?_⟩
  rw [nsmul_sub]
  change (y i : ℂ) - x i = i.val • (a : ℂ) - i.val • (a' : ℂ)
  linear_combination (norm:=abel) -eqn i

/-- Translating a fixed difference string by all elements of the set
counts each target at most `B` times by the line bound. -/
theorem translate_string (h : LineBound A B) (hd : d ≠ 0)
    (he : ∀ j : ℕ, j < L → j • d ∈ A-A) :
    L*A.card ≤ B * (2 • A - 1 • A).card := by
  let f : ℕ × ℂ → ℂ := fun p => p.1 • d + p.2
  have hf : ∀ p ∈ range L ×ˢ A, f p ∈ 2 • A - 1 • A := by
    intro p hp
    obtain ⟨hj,hx⟩ := mem_product.mp hp
    obtain ⟨y,hy,z,hz,he'⟩ := mem_sub.mp (he _ (mem_range.mp hj))
    rw [two_smul ℕ,one_smul]
    refine mem_sub.mpr ⟨_,mem_add.mpr ⟨y,hy,_,hx,rfl⟩,z,hz,?_⟩
    dsimp [f]
    rw [← he']
    abel
  rw [← card_range L,← card_product]
  apply card_le_mul_card_image_of_maps_to hf
  intro w _
  let T := (range L ×ˢ A).filter fun p => f p = w
  have hi : Set.InjOn Prod.snd (↑T : Set (ℕ × ℂ)) := by
    intro p hp q hq he'
    have hw := ((mem_filter.mp hp).2).trans (mem_filter.mp hq).2.symm
    change p.1 • d + p.2 = q.1 • d + q.2 at hw
    change p.2=q.2 at he'
    rw [he'] at hw
    have heq : (p.1 : ℝ) • d = (q.1 : ℝ) • d := by
      rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
      exact add_right_cancel hw
    exact Prod.ext (Nat.cast_injective (R:=ℝ) (smul_left_injective ℝ hd heq)) he'
  change T.card ≤ B
  rw [← card_image_of_injOn hi]
  apply h.by_diff (p:=w) (v:=d)
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp hp).1).2
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  refine ⟨-(p.1 : ℝ),?_⟩
  rw [neg_smul,Nat.cast_smul_eq_nsmul,← (mem_filter.mp hp).2]
  dsimp [f]
  abel

def threshold (B K : ℕ) : ℕ := (K^(B*K^3+1+1))^(B*K^3+1)

theorem small (h : LineBound A B) (hk : (A-A).card ≤ K*A.card) :
    A.card ≤ threshold B K := by
  by_contra! hn
  have ha := card_pos.mp ((Nat.zero_le _).trans_lt hn)
  obtain ⟨d,hd,he⟩ := box_collision (L:=B*K^3+1) ha hk hn
  have ht := (h.translate_string hd he).trans (Nat.mul_le_mul_left _ (iterated ha hk 2 1))
  rw [← mul_assoc] at ht
  have hu := Nat.le_of_mul_le_mul_right ht (card_pos.mpr ha)
  exact Nat.not_succ_le_self _ hu

def limit (B C : ℕ) := 8*C*threshold B (4096*(2*C)^10)

theorem energy_decay (h : LineBound A B) (hn : limit B C < A.card) :
    C*Dilations.additive A < A.card^3 := by
  by_contra! he
  obtain ⟨Y,hy,hc,hd⟩ := Progressions.extract (Nat.zero_le _ |>.trans_lt hn) he
  exact hn.not_ge (hc.trans (Nat.mul_le_mul_left _ ((h.mono hy).small hd)))

end LineBound

end Directions.BandGap.Lift


