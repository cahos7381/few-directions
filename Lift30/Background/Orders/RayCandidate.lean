module

public import Lift30.Background.Orders.RayWitness

/-!
# Vertices admitted independently and a single rotation orbit
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Ray

open scoped Classical
open Wiring Corners Jet
variable {P A B U O : Finset ℂ} {a b c d p q x y : ℂ} {F : PlaneMap}
  {h m n v o r s k j L M W : ℕ}

theorem candidates (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card)
    (hs : ∀ q ∈ A, q ∈ P ∨ 2*slack P < (Jet.hits P q).card)
    (hh : 0 < h) (ha : A.image F ⊆ roots h)
    (ht : Ray.threshold A.card (lines P).card h) : fits P := by
  obtain ⟨B,hc,_⟩ := completion hg (by omega) (by unfold slack;omega)
  have hb : A ⊆ B := by
    intro q hq
    rcases hs q hq with he|he
    · exact hc.sub he
    by_cases hp : q ∈ P
    · exact hc.sub hp
    exact (hc.2.2.2 q).mpr (Jet.threshold hg hp he)
  have h₁ := hc.card_dirs
  have h₂ := card_le_card hc.sub
  obtain ⟨L,hL⟩ := force hc.gen (by omega) (by omega) hb hh ha (by rwa [h₁])
  rw [h₁] at hL
  exact ⟨L,(image_mono L hc.sub).trans hL⟩

theorem from_roots (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card) (hh : 0 < h)
    (ha : roots h ⊆ P.image F) (ht : Ray.threshold h (lines P).card h) :
    fits P := by
  have hs : (roots h).image F.symm ⊆ P := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (ha hy)
    simpa only [AffineEquiv.symm_apply_apply] using hp
  apply force hg hn hm hs hh (F:=F)
  · simp [image_image,Function.comp_def]
  rwa [card_image_of_injective _ F.symm.injective,card_roots hh]

theorem from_rotation {g : ℂ} (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card) (hh : 0 < h)
    (hr : IsPrimitiveRoot g h) (hs : ∀ y ∈ P.image F, g*y ∈ P.image F)
    (ht : Ray.threshold h (lines P).card h) : fits P := by
  have hc := card_image_of_injective P F.injective
  have hex : ∃ p ∈ P.image F, p ≠ 0 := by
    by_contra! hf
    have := card_le_card (show P.image F ⊆ {0} from fun p hp => mem_singleton.mpr (hf p hp))
    rw [card_singleton] at this
    omega
  obtain ⟨p,hp,hz⟩ := hex
  let G := multiplyBy p⁻¹ (inv_ne_zero hz)
  refine from_roots hg hn hm hh (F:=F.trans G) ?_ ht
  have horbit (i : ℕ) : g^i*p ∈ P.image F := by
    induction i with
    | zero => simpa using hp
    | succ i ih => rw [pow_succ',mul_assoc]; exact hs _ ih
  let : NeZero h := ⟨hh.ne'⟩
  intro x hx
  obtain ⟨i,-,rfl⟩ := hr.eq_pow_of_pow_eq_one ((mem_roots hh).mp hx)
  obtain ⟨y,hy,he⟩ := mem_image.mp (horbit i)
  refine mem_image.mpr ⟨y,hy,?_⟩
  rw [AffineEquiv.trans_apply,he,multiplyBy_apply,mul_comm _ p,inv_mul_cancel_left₀ hz]

end Ray

end Directions
