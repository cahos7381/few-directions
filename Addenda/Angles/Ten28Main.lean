module

public import Addenda.Angles.Ten28Coordinates

/-!
# At most ten odd-order product pairs with the first double root fixed
-/

@[expose] public section
noncomputable section

namespace Directions

theorem jamison_torsion_odd_ten {S : Finset (ℂ × ℂ)} {h : ℕ} {d e f D : ℂ}
    (hh : 0 < h) (ho : Odd h) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots h) (hy : ∀ p ∈ S, p.2 ∈ Directions.roots h)
    (hPQ : ∀ p ∈ S, ((-1)*p.1^2+2*p.1+(-1))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 10 :=
  Ten28.ten ho hd hf hD (fun p hp => (mem_roots hh).mp (hx p hp))
    (fun p hp => (mem_roots hh).mp (hy p hp)) hPQ

end Directions
