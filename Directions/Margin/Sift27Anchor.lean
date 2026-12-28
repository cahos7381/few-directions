module

public import Directions.Margin.Sift27Rigid

/-!
# Picking a common incident row while retaining a dense edge set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a b c d u v w x y z : ℂ} {k t : ℝ}
variable {s : ℂ → ℂ} {x' y' z' : ℂ}
open Dilations
variable {E F : Finset (ℂ × ℂ)} {K D₀ : ℕ} {Q : Finset Five}

def sharing (E : Finset (ℂ × ℂ)) (x : ℂ) :=
  E.filter fun e => (x,e.2) ∈ E

def chop (E : Finset (ℂ × ℂ)) (x : ℂ) :=
  (sharing E x).filter fun e => e.1 ≠ x

theorem chop_spec {e : ℂ × ℂ} (h : e ∈ chop E x) :
    e ∈ E ∧ (x,e.2) ∈ E ∧ e.1 ≠ x := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  exact ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₁).2,h₂⟩

theorem chop_sub (E : Finset (ℂ × ℂ)) (x : ℂ) : chop E x ⊆ E :=
  fun _ h => (chop_spec h).1

theorem sharing_size (he : E ⊆ P ×ˢ P) (x : ℂ) :
    (sharing E x).card ≤ (chop E x).card + P.card := by
  have hsub : sharing E x ⊆ chop E x ∪ ({x} ×ˢ P) := by
    rintro ⟨p,y⟩ h
    by_cases hne : p = x
    · exact mem_union_right _ (mem_product.mpr
        ⟨mem_singleton.mpr hne,(mem_product.mp (he (mem_filter.mp h).1)).2⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hne⟩)
  simpa using (card_le_card hsub).trans (card_union_le (chop E x) ({x} ×ˢ P))

theorem sharing_count (he : E ⊆ P ×ˢ P) :
    E.card^2 ≤ P.card * ∑ x ∈ P, (sharing E x).card := by
  have hs : E.image Prod.snd ⊆ P := by
    intro y hy
    obtain ⟨e,he',rfl⟩ := mem_image.mp hy
    exact (mem_product.mp (he he')).2
  have ht : energy E Prod.snd ≤ ∑ x ∈ P, (sharing E x).card := by
    rw [energy_sum]
    simp_rw [sharing,card_as_sum]
    rw [sum_comm (s:=P)]
    refine sum_le_sum fun e _ => ?_
    rw [← card_as_sum]
    exact card_le_card_of_injOn Prod.fst (by
      intro w hw
      obtain ⟨hw',hwe⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨(mem_product.mp (he hw')).1,hwe ▸ hw'⟩)
      (fun w hw z hz h => Prod.ext h ((mem_filter.mp hw).2.trans (mem_filter.mp hz).2.symm))
  exact (image_bound E Prod.snd).trans (Nat.mul_le_mul (card_le_card hs) ht)

def step (K : ℕ) := 2*K^2

theorem anchor (he : E ⊆ P ×ˢ P) (hp : 0 < P.card)
    (hn : step K ≤ P.card) (hd : P.card^2 ≤ K*E.card) :
    ∃ x ∈ P, P.card^2 ≤ step K * (chop E x).card := by
  obtain ⟨x,hx,hmax⟩ := P.exists_max_image (fun x => (sharing E x).card) (card_pos.mp hp)
  have ht := sum_le_card_nsmul P (fun z => (sharing E z).card) ((sharing E x).card) hmax
  rw [smul_eq_mul] at ht
  have hh := (sharing_count he).trans
    (Nat.mul_le_mul_left P.card (ht.trans (Nat.mul_le_mul_left P.card (sharing_size he x))))
  have haux : P.card^2 ≤ K^2*((chop E x).card + P.card) := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hp 2)
    linarith only [Nat.pow_le_pow_left hd 2,Nat.mul_le_mul_left (K^2) hh]
  refine ⟨x,hx,?_⟩
  unfold step at hn ⊢
  linarith only [haux,Nat.mul_le_mul_right P.card hn]

end Directions.BandGap.Sift
