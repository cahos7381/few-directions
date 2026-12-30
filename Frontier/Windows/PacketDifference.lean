/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichTarget

/-!
# A dense common-difference fiber retains positive energy
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

open Dilations

variable {A X Y P U : Finset ℂ} {K C : ℕ} {d : ℂ} {E : Finset (ℂ × ℂ)}

def starts (E : Finset (ℂ × ℂ)) (X : Finset ℂ) := E.filter fun e => e.1 ∈ X

def parallel (E : Finset (ℂ × ℂ)) (d : ℂ) :=
  (E.filter fun e => difference e=d).image Prod.fst

theorem mem_parallel {x : ℂ} : x ∈ parallel E d ↔ (x,x+d) ∈ E := by
  constructor
  · intro hx
    obtain ⟨⟨a,b⟩,he,rfl⟩ := mem_image.mp hx
    obtain ⟨he,h⟩ := mem_filter.mp he
    change b-a=d at h
    rw [←h,add_sub_cancel]
    exact he
  exact fun hx => mem_image.mpr ⟨_,mem_filter.mpr ⟨hx,add_sub_cancel_left ..⟩,rfl⟩

theorem parallel_le (he : E ⊆ X ×ˢ P) : (parallel E d).card ≤ P.card :=
  card_le_card_of_injOn (fun x => x+d)
    (fun _ h => (mem_product.mp (he (mem_parallel.mp h))).2) (add_left_injective _).injOn

theorem parallel_sub (he : E ⊆ X ×ˢ P) : parallel E d ⊆ X :=
  fun _ h => (mem_product.mp (he (mem_parallel.mp h))).1

theorem parallel_card (E : Finset (ℂ × ℂ)) (d : ℂ) :
    (parallel E d).card = freq E difference d := by
  unfold parallel freq
  apply card_image_of_injOn
  rintro ⟨x,y⟩ h ⟨z,w⟩ h' he
  change x=z at he
  subst z
  exact Prod.ext rfl (sub_left_inj.mp ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm))

theorem starts_sub (he : E ⊆ X ×ˢ P) : starts E A ⊆ A ×ˢ P :=
  fun _ h => mem_product.mpr ⟨(mem_filter.mp h).2,(mem_product.mp (he (mem_filter.mp h).1)).2⟩

theorem starts_count (hm : ∀ x ∈ A, P.card ≤ K*freq E Prod.fst x) :
    P.card*A.card ≤ K*(starts E A).card := by
  have hd : (starts E A).card = ∑ x ∈ A, freq E Prod.fst x := by
    rw [←freq_sum (g:=Prod.fst) (C:=A) (D:=starts E A) (fun _ h => (mem_filter.mp h).2)]
    apply sum_congr rfl
    intro x hx
    unfold freq starts
    congr 1
    ext e
    simp only [mem_filter]
    aesop
  rw [hd,mul_sum,mul_comm,←smul_eq_mul,←sum_const]
  exact sum_le_sum hm

theorem energy_left (he : E ⊆ X ×ˢ P) (hd : (E.image difference).card ≤ K*P.card)
    (hm : P.card^2 ≤ C*E.card) (hn : 0 < P.card) :
    P.card^3 ≤ C^4*K^2*additive X := by
  have hi : energy E difference ≤ energy (P ×ˢ X) difference := by
    let send := fun w : (ℂ × ℂ) × ℂ × ℂ => (w.1.swap,w.2.swap)
    apply card_le_card_of_injOn send
    · rintro ⟨⟨x,y⟩,z,w⟩ hw
      obtain ⟨hx,hz,hd⟩ := eq_mem.mp hw
      obtain ⟨hx,hy⟩ := mem_product.mp (he hx)
      obtain ⟨hz,hw⟩ := mem_product.mp (he hz)
      refine eq_mem.mpr ⟨mem_product.mpr ⟨hy,hx⟩,mem_product.mpr ⟨hw,hz⟩,?_⟩
      change y-x=w-z at hd
      change x-y=z-w
      rw [←neg_sub y,hd,neg_sub]
    intro u _ v _ h
    exact Prod.ext (Prod.swap_injective (congrArg Prod.fst h))
      (Prod.swap_injective (congrArg Prod.snd h))
  have hh := (image_bound E difference).trans (Nat.mul_le_mul hd hi)
  have h₁ := Nat.pow_le_pow_left hh 2
  rw [mul_pow] at h₁
  have h₂ := h₁.trans (Nat.mul_le_mul_left _ (difference_energy P X))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < P.card^5 by positivity)
  linarith only [Nat.pow_le_pow_left hm 4,Nat.mul_le_mul_left (C^4) h₂]

theorem parallel_rich (he : E ⊆ X ×ˢ P) (hd : (E.image difference).card ≤ K*P.card)
    (hx : P.card ≤ K*X.card) (hm : ∀ x ∈ X, P.card ≤ K*freq E Prod.fst x)
    (hn : 0 < P.card) :
    ∃ d, P.card ≤ K^3*(parallel E d).card ∧
      (parallel E d).card^3 ≤ (K^4)^4*K^2*additive (parallel E d) := by
  have hc : P.card^2 ≤ K^2*E.card := by
    have hu := (starts_count hm).trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset ..)))
    linarith only [Nat.mul_le_mul_left P.card hx,Nat.mul_le_mul_left K hu]
  have he' := card_pos.mp (Nat.pos_of_mul_pos_left ((pow_pos hn 2).trans_le hc))
  obtain ⟨d,_,hmax⟩ := exists_max_image (E.image difference)
    (freq E difference) (he'.image _)
  have hf : E.card ≤ K*P.card*(parallel E d).card := by
    rw [parallel_card]
    apply le_trans _ (Nat.mul_le_mul_right _ hd)
    rw [←smul_eq_mul,←sum_const]
    simpa only [freq_sum (D:=E) (C:=E.image difference) (g:=difference)
      (fun _ h => mem_image_of_mem _ h)] using sum_le_sum hmax
  have ha : P.card ≤ K^3*(parallel E d).card := by
    apply Nat.le_of_mul_le_mul_left _ hn
    linarith only [hc,Nat.mul_le_mul_left (K^2) hf]
  refine ⟨d,ha,(Nat.pow_le_pow_left (parallel_le he) _).trans ?_⟩
  have hu := starts_count (A:=parallel E d) (fun x h => hm x (parallel_sub he h))
  apply energy_left (starts_sub he)
    ((card_le_card (image_mono _ (filter_subset ..))).trans hd) _ hn
  linarith only [Nat.mul_le_mul_left P.card ha,Nat.mul_le_mul_left (K^3) hu]

end Directions.BandGap.Lift.Rich
