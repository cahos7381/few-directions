module

public import Addenda.Counting.Critical28Core

/-!
# An exact multiplicative form and a sharp cost for nonzero multiplicities
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

variable {D : Finset ℂ} {g : ℕ}

variable {e : ℕ}

theorem RangeData.extend (r : RangeData (slice h T (b*b)) (slice h A b).card e j)
    (s : Split A T h b) (hcount :
      (catalogue T).card=(catalogue (slice h T (b*b))).card*2^q)
    (hq : q≤(proj h A).card-1) (hs : q≠0 → 2*(slice h A b).card<h) :
    RangeData T A.card e (j+q) := by
  have hc := r.cost
  have ht := s.size
  have hp := card_pos.mpr (in_fibre s.alone.1)
  have hg (he : 2≤e) : 2*e∣h := r.support he _ s.low.pos (slice_orbit h T (b*b))
  refine ⟨r.positive,by rw [hcount,r.count,pow_add,mul_assoc],?_,?_,?_⟩
  · split at hc <;> rename_i he
    · rw [ite_eq_left he]
      by_cases hh : q=0
      · omega
      have hm := Nat.mul_le_mul (show 3≤h by have := hs hh;omega) hq
      rw [mul_comm h] at hm
      omega
    rw [ite_eq_right he]
    have hn : 2≤e := by have := r.positive;omega
    by_cases hh : q=0
    · subst q
      rw [add_zero]
      omega
    obtain ⟨v,hv⟩ := hg hn
    have hm : e≤(slice h A b).card := by
      exact (Nat.le_mul_of_pos_left _ (by omega : 0<4*j+1)).trans hc
    have hv' : 2≤v := by
      have : 2*e<v*(2*e) := by rw [mul_comm v,←hv];exact (Nat.mul_le_mul_left 2 hm).trans_lt (hs hh)
      by_contra! h
      have := Nat.mul_le_mul_right (2*e) (show v≤1 by omega)
      rw [one_mul] at this
      omega
    have hl := Nat.mul_le_mul_left (2*e) hv'
    have hl' : 4*e≤h := by omega
    have he' := Nat.mul_le_mul hq hl'
    rw [show (4*(j+q)+1)*e = (4*j+1)*e+q*(4*e) by ring]
    omega
  · intro he
    obtain ⟨v,hv⟩ := r.factor he
    obtain ⟨u,hu⟩ := hg he
    refine ⟨v+((proj h A).card-1)*u,?_⟩
    rw [ht,hv]
    exact (congrArg (fun w => ((proj h A).card-1)*w+(2*v+1)*e) hu).trans (by ring)
  intro he g hg' ho
  exact r.support he _ hg' (fun _ hx _ hy => ho _ (slice_sub hx) _ (slice_sub hy))

theorem spectrum (f : Solution A T) (hr : RigidChoice T) :
    ∃ e j, RangeData T A.card e j := by
  induction A using Finset.strongInductionOn generalizing T with
  | _ A ih =>
    have hp : 0<A.card := by have := f.width;omega
    by_cases hk : 2≤A.card
    · by_cases hn : Punctured T A.card
      · exact ⟨_,_,primitive_data hk hn⟩
      rcases recursion f hr hk hn with h|⟨h,-,b,s,he⟩
      · exact ⟨_,_,binary_data hp (h.pair f hr hk)⟩
      have hs : slice h A b ⊂ A :=
        ssubset_iff_of_subset slice_sub |>.mpr (by
          by_contra! hf
          have hh : A⊆slice h A b := fun _ hx => hf _ hx
          exact s.smaller.not_ge (card_le_card hh))
      obtain ⟨e,j,r⟩ := ih _ hs s.inner s.rigid
      split at he
      next hc => exact ⟨_,_,r.extend s he le_rfl (fun _ => full_spacing s f hn hc)⟩
      next hc =>
        rw [show (1:ℕ)=2^0 by decide] at he
        exact ⟨_,_,r.extend s he (Nat.zero_le _) (by simp)⟩
    exact ⟨_,_,binary_data hp (single f hr (by omega))⟩

end Critical

end Bands
end Directions
