module

public import Addenda.Limits.PackSlope
public import Addenda.Limits.PackExact

/-!
# The least eventual quasiperiod on even polygon sizes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical
open Trim LinearBound

namespace Triple
namespace Packing

variable {h i j k l n m a b c d t : ℕ} {z x y p : ℂ}
variable {L R W : List ℕ} {A X : Finset ℂ}

theorem detect210 (he : Even h) (ht : intercept h = 1074) : h % 420 = 210 := by
  rw [Nat.even_iff] at he
  unfold intercept bonus at ht
  split_ifs at ht <;> omega

theorem detect420 (ht : intercept h = 240) : h % 8 = 4 := by
  unfold intercept bonus at ht
  split_ifs at ht <;> omega

theorem necessary (hd : Even d) (ht : flat n d twelve) : 840 ∣ d := by
  have ha : Even (210+n*840) := Even.add (by decide : Even 210) (Even.mul_left (by decide) _)
  have hb : Even (420+n*840) := Even.add (by decide : Even 420) (Even.mul_left (by decide) _)
  have h₁ := detect210 (ha.add hd) (by
    rw [intercept_eq hd ht (by omega) ha,shift_intercept.many];decide)
  have h₂ := detect420 (h := 420+n*840+d) (by
    rw [intercept_eq hd ht (by omega) hb,shift_intercept.many];decide)
  omega

theorem sufficient (hd : 840 ∣ d) : flat n d twelve := by
  intro h _ _
  obtain ⟨m,rfl⟩ := hd
  rw [delta3]
  rw [show 3*(840*m) = (3*m)*840 by ring,show 2*(840*m) = (2*m)*840 by ring,
    mul_comm 840 m]
  simp only [expand,shift_slope.many,shift_intercept.many]
  push_cast
  ring

theorem equivalence (hd : Even d) :
    (∃ n : ℕ, ∀ h, n ≤ h → Even h →
      value (h+3*d) + 3*value (h+d) = 3*value (h+2*d) + value h) ↔ 840 ∣ d := by
  have H (h : ℕ) (hh : 0 < h) (hv : Even h) :
      delta d (delta d (delta d twelve)) h = 0 ↔
      value (h+3*d) + 3*value (h+d) = 3*value (h+2*d) + value h := by
    rw [delta3,←total (by omega) (hv.add (hd.mul_left 3)),
      ←total (by omega) (hv.add (hd.mul_left 2)),←total (by omega) (hv.add hd),←total hh hv]
    omega
  constructor
  · rintro ⟨n,hn⟩
    exact necessary (n := n+1) hd (fun h hh hv => (H h (by omega) hv).mpr (hn _ (by omega) hv))
  intro he
  exact ⟨1,fun h hh hv => (H h hh hv).mp (sufficient he h hh hv)⟩

end Packing
end Triple

end Trace

end Directions
