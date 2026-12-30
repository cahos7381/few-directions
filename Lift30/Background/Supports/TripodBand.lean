module

public import Lift30.Background.Supports.TripodSpectrum

/-!
# An extended all-orders interval, including all prescribed run lengths
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Three

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Flank
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
theorem short_run (hn : 6≤n) (hk : k+3≤n) (hp : 0<N)
    (hg : IsPrimitiveRoot g N) (hl : 2*n≤m+3) (hu : m+18≤5*n) :
    Run.Has g N n m k ↔ m≤N := by
  refine ⟨fun h => (host_bound hp h).2,?_⟩
  intro h
  have hf := bridge_all (by omega : 3≤n-3) (by omega) (by omega) h hg
  rw [show n-3+3=n by omega] at hf
  exact more_vertices (by omega) hf

theorem extended_order (hn : 6≤n) (hp : 0<N) (hl : 2*n≤m+3) (hu : m+18≤5*n) :
    Run.Order n m N ↔ m≤N := by
  constructor
  · rintro ⟨S,-,hm,hf⟩
    exact hm ▸ hf.fits.count hp
  intro h
  have hg := Complex.isPrimitiveRoot_exp N hp.ne'
  obtain ⟨S,-,-,hs,hc,he⟩ := host_exact (by omega : 5≤n) le_rfl hp hg
    ((short_run hn (by omega) hp hg hl hu).mpr h)
  exact ⟨S,hs,hc,he⟩

theorem extended (hn : 6≤n) (ht : 2≤t) (hs : t≤n) (hp : 0<N)
    (hg : IsPrimitiveRoot g N) (hl : 2*n≤m+3) (hu : m+18≤5*n) :
    Run.Has g N n m t ↔ m≤N ∧ m+(t-2).choose 2≤n.choose 2 ∧
      (t+2=n → m+10=4*n → 5*n≤N+14) := by
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := host_bound hp h
    refine ⟨h₂,ceiling ht (by omega) hg h,?_⟩
    rintro rfl he
    rw [two_iff (by omega) hp hg (by omega)] at h
    omega
  rintro ⟨hN,h,hc⟩
  by_cases he : t+3≤n
  · exact (short_run hn he hp hg hl hu).mpr hN
  have hm : m≤4*t-2 := by
    have hv := Nat.choose_le_choose 2 (by omega : n≤t+2)
    rw [ceiling_two (by omega)] at hv
    omega
  by_cases he' : t+2=n
  · subst n
    rw [two_iff (by omega) hp hg (by omega)]
    omega
  have ht' : m+11≤4*n := by
    have hv := Nat.choose_le_choose 2 (by omega : n≤t+1)
    have hw : (t+1).choose 2=t+t.choose 2 := by rw [Nat.choose_succ_succ,Nat.choose_one_right]
    rw [hw,Run.loss ht] at hv
    omega
  exact (first_band (by omega) ht hs hp hg hl ht').mpr ⟨hN,h⟩

end Turn.Three

end Directions
