module

public import Directions.Reduction.BaryBase

/-!
# A common sum for all sharp enlargements of a protected set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Bary

open scoped Classical
open Wiring Jet Polynomial
variable {P S A T : Finset ℂ} {x y z p q a b : ℂ} {t u d : ℝ}
  {n m k i j r : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

theorem sharp (hp : Regular P) (hr : Index P r) (hd : D ⊆ slopeSet P)
    (hc : inside P A D) (hs : A ⊆ S) (hsp : S ⊆ P)
    (ht : t ∈ slopeSet P) (ha : activeSet P t ⊆ S)
    (hx : x ∈ activeSet P t) (hxa : x ∉ A)
    (hn : S.card = r+2*D.card+1) (hk : A.card+k = r+2*D.card) :
    mix P A k ≠ 0 ∧ total S * mix P A k = mix P A (k+1) + total A * mix P A k := by
  obtain ⟨y,hy,hne,he⟩ := partner hp ht hx
  have hf := forced hp hsp ha hx hy hne he
  have he' : A ⊆ S.erase x :=
    fun _ hz => mem_erase.mpr ⟨fun e => hxa (e ▸ hz),hs hz⟩
  rw [first_after hp hr hd hc hk he' (by rw [card_erase_of_mem (ha hx)];omega)] at hf
  have hl : inside P S D := fun u hu => (hc u hu).trans hs
  have ho : t ∉ D := fun h => hxa (hc _ h hx)
  constructor
  · intro hz
    rw [hz,map_zero,eval_zero] at hf
    exact hf rfl
  have hh := second_after hp hr hd hc hk hs (j:=0) (by omega)
  rw [tight_zero hp hr hd hl ht ho ha hn.le,zero_add] at hh
  exact hh

theorem common_after (hp : Regular P) (hr : Index P r) (hd : D ⊆ slopeSet P)
    (hc : inside P A D) (hs : A ⊆ S) (hsp : S ⊆ P)
    (ht : t ∈ slopeSet P) (ha : activeSet P t ⊆ S)
    (hx : x ∈ activeSet P t) (hxa : x ∉ A)
    (hn : S.card = r+2*D.card+1)
    (hs' : A ⊆ T) (hu : u ∈ slopeSet P) (ha' : activeSet P u ⊆ T)
    (ho : u ∉ D) (hn' : T.card = r+2*D.card+1) :
    ∑ z ∈ S, z = ∑ z ∈ T, z := by
  have hl : A ⊆ S.erase x :=
    fun _ hz => mem_erase.mpr ⟨fun e => hxa (e ▸ hz),hs hz⟩
  have he := card_le_card hl
  rw [card_erase_of_mem (ha hx)] at he
  let k := r+2*D.card-A.card
  have hk : A.card+k = r+2*D.card := by dsimp [k];omega
  have hh : inside P T D := fun v hv => (hc v hv).trans hs'
  obtain ⟨hz,heq⟩ := sharp hp hr hd hc hs hsp ht ha hx hxa hn hk
  have hv := second_after hp hr hd hc hk hs' (j:=0) (by omega)
  rw [tight_zero hp hr hd hh hu ho ha' hn'.le,zero_add] at hv
  exact total_inj (mul_right_cancel₀ hz (heq.trans hv.symm))

end Bary

end Directions
