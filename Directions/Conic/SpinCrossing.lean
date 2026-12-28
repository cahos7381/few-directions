module

public import Directions.Conic.SpinPaired

/-!
# A two-element fiber still permits the next difference
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring
variable {P Q V X : Finset ℂ} {A E : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z p q : ℂ} {a b c : ℝ} {i j k n m D W : ℕ} {F : PlaneMap}

open Phase
variable {r w d z₁ z₂ : ℂˣ}

theorem unhurt (hs : (defect A s).card≤1) (hx : u∈A) (hy : -u∈A) :
    s/u∈A ∨ s/(-u)∈A := by
  by_contra! h
  exact neg_diff u (card_le_one.mp hs _ (mem_filter.mpr ⟨hy,h.2⟩) _
    (mem_filter.mpr ⟨hx,h.1⟩))

theorem SmallHoles.turn_pair (h : SmallHoles A s t)
    (hx : u∈A) (hy : -u∈A) (hp : w∈A) (hq : -w∈A) :
    t/(s/u)∈A ∨ t/(s/(-u))∈A ∨ s/(t/w)∈A ∨ s/(t/(-w))∈A := by
  by_contra! hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hn
  have hy' : ∀ a∈defect A t, -a∉A := by
    intro a ha hna
    rcases unhurt h.fst hx hy with hb|hb
    · have he := card_le_one.mp h.snd _ (mem_filter.mpr ⟨hb,h₁⟩) _ ha
      have hc : s/(-u)∈A := by rwa [div_neg,he]
      apply neg_diff a
      have he' := card_le_one.mp h.snd _ (mem_filter.mpr ⟨hc,h₂⟩) _ ha
      rwa [div_neg,he] at he'
    have he := card_le_one.mp h.snd _ (mem_filter.mpr ⟨hb,h₂⟩) _ ha
    have hc : s/u∈A := by rw [←neg_neg u,div_neg,he];exact hna
    apply neg_diff a
    have he' := card_le_one.mp h.snd _ (mem_filter.mpr ⟨hc,h₁⟩) _ ha
    rwa [div_neg,he'] at he
  have ht : t/w∈A := by_contra fun he => hy' _ (mem_filter.mpr ⟨hp,he⟩) hq
  have ht' : t/(-w)∈A :=
    by_contra fun he => hy' _ (mem_filter.mpr ⟨hq,he⟩) (by simpa)
  have he := card_le_one.mp h.fst _ (mem_filter.mpr ⟨ht',h₄⟩) _ (mem_filter.mpr ⟨ht,h₃⟩)
  exact neg_diff w (div_right_injective he)

theorem SmallHoles.step (h : SmallHoles A s t) (hv : v∈A/A) : v/(t/s)∈A/A := by
  have h₀ := pairs_large hv
  have h₁ := h.size
  have h₂ := h.fst
  have h₃ := h.snd
  by_cases hn : (pairsAt A v).card=2
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0<(pairsAt A v).card by omega)
    obtain ⟨hx,hy⟩ := h.both hn hx
    have ha := owners_sub hx
    have hb := owners_sub hy
    have hc := owners_sub (h.twin hx)
    have hd := owners_sub (h.twin hy)
    have hforce {p q : ℂˣ} (he : p/q=v) (hp : p∈A) (hp' : t/(s/q)∈A) : v/(t/s)∈A/A := by
      have hh := div_mem_div hp hp'
      simpa [←he,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hh
    have hback {p q : ℂˣ} (he : p/q=v) (hq : q∈A) (hq' : s/(t/p)∈A) : v/(t/s)∈A/A := by
      simpa [←he,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using div_mem_div hq' hq
    rcases h.turn_pair ha hc hb hd with hh|hh|hh|hh
    · exact hforce (q:=x) (mul_div_cancel_right v x) hb hh
    · exact hforce (by rw [neg_div_neg_eq,mul_div_cancel_right]) hd hh
    · exact hback (mul_div_cancel_right v x) ha hh
    exact hback (by rw [neg_div_neg_eq,mul_div_cancel_right]) hc hh
  exact step_of_many (by omega)

end Turn

end Directions
