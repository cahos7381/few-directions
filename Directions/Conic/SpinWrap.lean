module

public import Directions.Conic.SpinOrders

/-!
# At least two unmatched endpoints across the cut in the slope order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}
variable {R B : Finset ℕ} {b₀ a₀ : ℂ × ℂ} {H J : ℕ}

theorem first_last (hP : Regular P) (hm : (lines P).card=m+1) (hx : x∈P) :
    place P 0 x+place P (m+1) x+1=(P.card : ℤ) := by
  have he : Wiring.lower P 0 x ∪ Wiring.lower P (m+1) x=P.erase x := by
    ext y
    rw [mem_union,lower_iff,lower_iff,mem_erase]
    rcases eq_or_ne y x with rfl|hy
    · simp [precedes_irrefl]
    by_cases hp : y∈P
    · have ht := hP.tick_lt hp hx hy
      rw [slope_count hP,hm] at ht
      have hv := hP.re_ne hp hx hy
      simp [precedes,ht,ht.not_ge,hy,hp]
      exact hv
    simp [hp]
  have hd : Disjoint (Wiring.lower P 0 x) (Wiring.lower P (m+1) x) := by
    apply disjoint_left.mpr
    intro y hy he
    obtain ⟨hp,hq⟩ := lower_iff.mp hy
    have hh := (lower_iff.mp he).2
    have hn : y≠x := fun e => precedes_irrefl _ _ _ (e ▸ hq)
    have ht := hP.tick_lt hp hx hn
    rw [slope_count hP,hm] at ht
    unfold precedes at *
    rcases hq with hh'|hh' <;> rcases hh with hu|hu <;> first | omega | exact hh'.1.not_gt hu.1
  have ht := card_erase_add_one hx
  rw [←he,card_union_of_disjoint hd] at ht
  unfold place
  omega

theorem outer_pair (hP : Regular P) (hm : (lines P).card=m+1) (hh : 0<m)
    (hn : 0<P.card) : 2≤(holes P 0).card+(holes P m).card := by
  obtain ⟨x,hx,hl⟩ := P.exists_min_image (place P 0) (card_pos.mp hn)
  obtain ⟨j,hj⟩ := even_steps hP 0
  obtain ⟨k,hk⟩ := even_steps hP m
  have hu : x∈holes P 0 ∨ x∈holes P m := by
    by_contra! he
    have ha : active P 0 x := by_contra fun hn => he.1 (mem_filter.mpr ⟨hx,hn⟩)
    have hb : active P m x := by_contra fun hn => he.2 (mem_filter.mpr ⟨hx,hn⟩)
    obtain ⟨y,hy⟩ := ha
    obtain ⟨z,hz⟩ := hb
    have hyz : y=z := by
      apply hP.place_inj 0 hy.snd hz.snd
      have hc := hP.swap hy
      have ht := hP.swap hz
      have hv := hP.swap hz.flip
      have hi := first_last hP hm hx
      have hs := first_last hP hm hz.snd
      have h₁ := hl y hy.snd
      have h₂ := hl z hz.snd
      omega
    exact hh.ne ((hyz ▸ hy : Edge P 0 x z).index hz)
  rcases hu with he|he
  · have := card_pos.mpr (show (holes P 0).Nonempty from ⟨x,he⟩)
    omega
  have := card_pos.mpr (show (holes P m).Nonempty from ⟨x,he⟩)
  omega

end Turn

end Directions
