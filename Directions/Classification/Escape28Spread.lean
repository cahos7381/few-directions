module

public import Directions.Classification.Escape28Energy

/-!
# Small angular packets carry many edges below the two-direction threshold
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28

variable {P T D : Finset ℂ} {q t B : ℝ} {a : ℕ}

/-- Fixed slack and an angular scale small enough to use the same strip bounds. -/
structure Slack (P : Finset ℂ) (B : ℝ) (a : ℕ) (q : ℝ) : Prop where
  general : General P
  size : 0 < P.card
  isotropic : Isotropic P
  two : 2 ≤ a
  diam : ∀ p ∈ P, ∀ y ∈ P, ‖p-y‖ ≤ B
  thin : 2*(a:ℝ)^2*B*q ≤ 1
  scale : q^2 ≤ (a:ℝ)⁻¹
  gap : ((codes P).card:ℝ) ≤ (2-(10+2*B^2)*(a:ℝ)⁻¹)*P.card

theorem Size.factor_lower (h : Size q t) (ha : 2 ≤ a) (hq : q^2 ≤ (a:ℝ)⁻¹) :
    4-13*(a:ℝ)⁻¹ ≤ factor a t * (4-q^2) := by
  obtain ⟨hi,hu⟩ := inverse_bounds ha
  have ht : t^2 ≤ (a:ℝ)⁻¹ := by nlinarith [h.tiny,h.start,h.pos]
  have hf : 1-3*(a:ℝ)⁻¹ ≤ factor a t := by
    have h₁ : (1-(a:ℝ)⁻¹)^2 ≤ 1 := by nlinarith
    have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg t)
    unfold factor
    linarith [sq_nonneg (a:ℝ)⁻¹]
  linarith only [hf,hq,mul_le_mul_of_nonneg_right (h.factor_bounds ha).2 (sq_nonneg q)]

theorem remainder_upper (h : Size q t) (hs : Slack P B a q)
    (ht : T ⊆ codes P) (hsep : BandGap.Apart T (t/q^2))
    (hl : ∀ d ∈ T, a ≤ (node (codes P) (t/q^2) d).card) :
    (4-13*(a:ℝ)⁻¹) * (P.card:ℝ)^2 ≤
      2*(1+(a:ℝ)⁻¹)*(codes P).card*P.card + B^2*(remainder P T q t).card := by
  let R := remainder P T q t
  let V := T.biUnion (packet P q t)
  have hv : V ⊆ long P q := by
    intro e he
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp he
    exact (mem_edges.mp hd).1
  have he : lengthSum R + lengthSum V = lengthSum (long P q) :=
    sum_sdiff hv
  have hr : lengthSum R ≤ B^2*R.card := by
    rw [mul_comm,← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro e he'
    obtain ⟨⟨hx,hy,_⟩,_⟩ := mem_long.mp (mem_sdiff.mp he').1
    exact pow_le_pow_left₀ (norm_nonneg _) (hs.diam _ hx _ hy) _
  have hf := h.factor_bounds hs.two
  have h₁ := mul_le_mul_of_nonneg_right (h.factor_lower hs.two hs.scale) (sq_nonneg (P.card:ℝ))
  rw [mul_assoc] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (long_length hs.isotropic h.pos.le) hf.1)
  rw [← he,mul_add,add_comm] at h₂
  exact h₂.trans (add_le_add (large_energy hs.general hs.isotropic h hs.two ht hsep hs.diam
    hs.thin hl) ((mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) hf.2).trans hr))

theorem spread (h : Size q t) (hs : Slack P B a q)
    (ht : T ⊆ codes P) (hsep : BandGap.Apart T (t/q^2))
    (hl : ∀ d ∈ T, a ≤ (node (codes P) (t/q^2) d).card) :
    4*P.card^2 < a*(remainder P T q t).card := by
  by_contra! hsmall
  have h₁ := remainder_upper h hs ht hsep hl
  have hi := (inverse_bounds hs.two).1
  have hn : 0 < (P.card:ℝ) := by exact_mod_cast hs.size
  have h₂ : ((remainder P T q t).card:ℝ) ≤ (a:ℝ)⁻¹ * (4*P.card^2) := by
    rw [le_inv_mul_iff₀ (inv_pos.mp hi)]
    exact_mod_cast hsmall
  have h₃ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs.gap (by positivity : 0 ≤ 2*(1+(a:ℝ)⁻¹))) hn.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg B)
  linarith only [h₁,h₃,h₄,show 0 < (a:ℝ)⁻¹*(P.card:ℝ)^2 by positivity,
    show 0 ≤ (10+2*B^2)*((a:ℝ)⁻¹)^2*(P.card:ℝ)^2 by positivity]

theorem edges_bound (hg : General P) (D : Finset ℂ) (q : ℝ) :
    (edges P D q).card ≤ P.card*D.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun e : ℂ × ℂ => (e.1,fan e.1 e.2))
  · rintro ⟨x,y⟩ he
    obtain ⟨hl,hc⟩ := mem_edges.mp he
    have hxy := (mem_long.mp hl).1
    exact mem_product.mpr ⟨hxy.1,by change code (y-x) ∈ D; rwa [code_sub_swap]⟩
  · rintro ⟨x,y⟩ he ⟨v,z⟩ hf h
    obtain ⟨rfl,hh⟩ := Prod.mk.inj h
    obtain ⟨hx,hy,hne⟩ := (mem_long.mp (mem_edges.mp he).1).1
    obtain ⟨_,hz,hne'⟩ := (mem_long.mp (mem_edges.mp hf).1).1
    have hi := hg.fan_injective hx (erase_subset x P) (notMem_erase x P)
    exact Prod.ext rfl (hi (mem_erase.mpr ⟨hne.symm,hy⟩) (mem_erase.mpr ⟨hne'.symm,hz⟩) hh)

end Directions.BandGap.Escape28
