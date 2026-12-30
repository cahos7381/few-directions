module

public import Addenda.Angles.AngleFlatTies

/-!
# The period is the exact lattice obstruction on the affine span
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleFlat

open scoped Classical
open AngleGrid AngleRay AngleSieve Matrix
variable {ι : Type} {a i j k l : ι} {t : ℤ} {M N J K d u m n b : ℕ}
  {f g : ι → ℝ} {z v w : ι → ℤ}

theorem force (hz : tied a f N z) (hv : onGrid a f M v) (hb : ∀ i,|z i|≤(b:ℤ)) :
    onGrid a f (N+(4*b+2*N+1)*M) (buffer v z (4*b+2*N+1)) := by
  have hn : 0<N+(4*b+2*N+1)*M := Nat.add_pos_right _ (Nat.mul_pos (by omega) hv.1)
  refine ⟨hn,by simp [buffer,hz.1,hv.2.1],?_⟩
  intro i j k l t ht
  rw [grid_le hn]
  have he : slack (N+(4*b+2*N+1)*M) (buffer v z (4*b+2*N+1)) i j k l t=
      slack M v i j k l t + ((4*b+2*N:ℕ):ℤ)*slack M v i j k l t + slack N z i j k l t := by
    simp only [buffer,slack,rise,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_one]
    ring
  rw [he]
  exact buffer_sign (sign_le hv ht) (sign_lt hv ht) (sign_le hv ht) (sign_lt hv ht)
    (hz.2 _ _ _ _ _ ht) (slack_bound hb ht N i j k l)

variable [Fintype ι]

theorem index_dvd (hz : tied a f N z) : period a f∣N := by
  obtain ⟨M,⟨v,hv⟩,_⟩ := initial a f
  obtain ⟨b,hb⟩ := finite_size a z
  have hd : period a f∣M := period_dvd ⟨_,hv⟩
  exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hd _)).mpr
    (period_dvd ⟨_,force hz hv hb⟩)

theorem index_tied (a : ι) (f : ι → ℝ) : ∃ z,tied a f (period a f) z := by
  obtain ⟨_,⟨z,hz⟩,⟨v,hv⟩⟩ := (period_spacing a f).2.1
  exact ⟨_,remove (from_grid hv) (from_grid hz)⟩

theorem index_iff : period a f∣N ↔ ∃ z,tied a f N z := by
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨v,hv⟩ := index_tied a f
    exact ⟨_,times hv b⟩
  rintro ⟨_,h⟩
  exact index_dvd h

end AngleFlat

end Directions
