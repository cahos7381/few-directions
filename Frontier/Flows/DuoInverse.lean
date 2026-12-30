/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.DuoBalance

/-!
# A conic trace or a large repeated displacement from three rays
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Duo

open Complex Corners Grid Views Views.Spread Dilations Observers

variable {X Y U P : Finset ℂ} {x y d : ℂ} {f g : ℂ → ℂ}
  {E F : Finset (ℂ × ℂ)} {K B T C : ℕ}

def Gift (X Y : Finset ℂ) (E : Finset (ℂ × ℂ)) (T C : ℕ) : Prop :=
  (∃ d, ∃ A ⊆ Rich.parallel E d, T ≤ C*A.card ∧ A.card^3 ≤ C*additive A) ∨
    ∃ x ∈ X, ∃ A ⊆ Y, General A ∧ OnConic (insert x A) ∧ T ≤ C*A.card

theorem inverse (K : ℕ) :
    ∃ C, 0 < C ∧ ∀ {X Y : Finset ℂ} {E : Finset (ℂ × ℂ)} {T B : ℕ} {f g : ℂ → ℂ},
      Sample E f g → E ⊆ X ×ˢ Y → X.card ≤ K*T → Y.card ≤ K*T →
      T^2 ≤ K*E.card → (E.image (word f g)).card ≤ K*T →
      LineBound Y B → C*B < T → Gift X Y E T C := by
  let p := price K
  let L := p*K^2
  obtain ⟨c,hc,h⟩ := Rich.packet_inverse L
  let C := p*K*c+c+2*p+1
  refine ⟨C,Nat.succ_pos _,?_⟩
  intro X Y E T B f g hs he hx hy hm hw hb hT
  have ht := (Nat.zero_le _).trans_lt hT
  rcases hs.branch he ht hx hm hw with ⟨a,ha⟩|⟨x,hx',z,_,hn,hz⟩
  · have hv : fixed E f a ⊆ X ×ˢ Y := (filter_subset ..).trans he
    have hY : T ≤ p*K*Y.card := by
      apply Nat.le_of_mul_le_mul_left _ ht
      calc
        T*T ≤ p*(fixed E f a).card := by rw [←sq];exact ha
        _ ≤ p*(X.card*Y.card) :=
          Nat.mul_le_mul_left _ ((card_le_card hv).trans_eq (card_product ..))
        _ ≤ p*(K*T*Y.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hx)
        _ = _ := by ring
    have hX : K*T ≤ L*Y.card := (Nat.mul_le_mul_left _ hY).trans_eq (by unfold L;ring)
    have hE : Y.card^2 ≤ L*(fixed E f a).card := by
      apply (Nat.pow_le_pow_left hy _).trans
      rw [mul_pow]
      exact (Nat.mul_le_mul_left _ ha).trans_eq (by unfold L p;ring)
    rcases h (Or.inr hb) (hx.trans hX) (Sift.valid X f) hv hE
      ((hs.dictionary a).trans (hw.trans hX)) with h' | ⟨d,A,hA,hv',hu⟩
    · apply (hT.not_ge _).elim
      apply (hY.trans (Nat.mul_le_mul_left _ h')).trans
      rw [←mul_assoc]
      exact Nat.mul_le_mul_right _ (by unfold C;omega)
    refine Or.inl ⟨d,A,hA.trans (Rich.parallel_mono (filter_subset ..)),?_,
      hu.trans (Nat.mul_le_mul_right _ (by unfold C;omega))⟩
    apply (hY.trans (Nat.mul_le_mul_left _ hv')).trans
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold C;omega)
  let A := coincide E f g x z
  have hA : A ⊆ Y := coincide_sub he
  have ha : 2*B < A.card := by
    by_contra! hh
    apply hT.not_ge
    apply (hz.trans (Nat.mul_le_mul_left _ hh)).trans
    rw [show price K*(2*B) = 2*p*B by unfold p;ring]
    exact Nat.mul_le_mul_right _ (by unfold C;omega)
  obtain ⟨_,h'⟩ := hs.skew hn (card_pos.mp ((Nat.zero_le _).trans_lt ha))
  have hu := h'.resolve_left (fun hl => (show B < A.card by omega).not_ge (hb A hA hl))
  have hc' : OnConic A := by
    obtain ⟨a,b,c,d,e,w,hv,hw⟩ := hu
    exact ⟨a,b,c,d,e,w,hv,fun _ h => hw _ (mem_insert_of_mem h)⟩
  exact Or.inr ⟨x,hx',A,hA,(hb.mono hA).general_of_conic hc' ha,hu,
    hz.trans (Nat.mul_le_mul_right _ (show p ≤ C by unfold C;omega))⟩

theorem translated (hg : General Y) (hs : E ⊆ X ×ˢ Y) (hA : U ⊆ Rich.parallel E d) :
    General U := by
  have h (x) (hx : x ∈ U) : x+d ∈ Y := (mem_product.mp (hs (Rich.mem_parallel.mp (hA hx)))).2
  intro x hx y hy z hz hxy hxz hyz hcol
  have hn := hg.turn_ne (h x hx) (h y hy) (h z hz)
    ((add_left_injective d).ne hxy) ((add_left_injective d).ne hxz)
    ((add_left_injective d).ne hyz)
  apply hn
  rw [turn,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  exact (collinear_iff_turn hxy hxz).mp hcol

def sizeFor (C : ℕ) := C*(3^Rich.power C+11)

theorem Gift.absorb (h : Gift X Y E T C) (hs : E ⊆ X ×ˢ Y) (ht : sizeFor C < T)
    (hf : Full P U) (hg : General U) (hy : Y ⊆ U) (hx : X ⊆ P) :
    ∃ x ∈ X, x ∈ U := by
  rcases h with ⟨d,A,hA,hn,he⟩|⟨x,hx',A,hA,_,ho,hn⟩
  · have hm := Rich.energy_power (LineBound.of_general (translated (hg.mono hy) hs hA)) he
    apply (ht.not_ge _).elim
    exact hn.trans (Nat.mul_le_mul_left _ (hm.trans (Nat.le_add_right ..)))
  refine ⟨x,hx',?_⟩
  obtain ⟨_,q,_,rfl⟩ := hf
  refine mem_filter.mpr ⟨hx hx',?_⟩
  by_contra he
  have hu := Corners.limit (q:=q) hg (fun _ h => (mem_filter.mp h).2) (hA.trans hy) ho he
  exact ht.not_ge (hn.trans (Nat.mul_le_mul_left _ (hu.trans
    ((show 4 ≤ (11:ℕ) by decide).trans (Nat.le_add_left ..)))))

end Directions.BandGap.Lift.Duo
