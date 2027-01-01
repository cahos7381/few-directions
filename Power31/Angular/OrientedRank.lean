/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.NoCollapseInput

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-- A signed physical coordinate measured from a freely chosen origin. -/
def Axis (T : Table) (g : ℕ → ℝ) :=
  ∃ p q : ℝ, |p| = 1 ∧ ∀ i, g i = p*T.f i+q

def band (g : ℕ → ℝ) (u v : ℝ) (i : ℕ) := u ≤ g i ∧ g i ≤ v
def share (a n : ℕ) (g : ℕ → ℝ) (u v : ℝ) := mass a n (band g u v)

/-- A strict upper margin inside the closed rank interval. -/
def room (a n : ℕ) (g : ℕ → ℝ) (v : ℝ) := ∃ i, a ≤ i ∧ i ≤ a+n ∧ v < g i

variable {T : Table} {g : ℕ → ℝ} {a n i j k : ℕ} {u v u' v' H : ℝ}

theorem Axis.forward (T : Table) (z : ℝ) : Axis T (fun i => T.f i - z) :=
  ⟨1,-z,abs_one,fun i => by ring⟩

theorem Axis.reverse (T : Table) (z : ℝ) : Axis T (fun i => z - T.f i) :=
  ⟨-1,z,by norm_num,fun i => by ring⟩

theorem Axis.recenter (h : Axis T g) (z : ℝ) : Axis T (fun i => g i - z) := by
  obtain ⟨p,q,hp,hg⟩ := h
  exact ⟨p,q-z,hp,fun i => by simp only [hg];ring⟩

theorem Axis.flip (h : Axis T g) (z : ℝ) : Axis T (fun i => z - g i) := by
  obtain ⟨p,q,hp,hg⟩ := h
  exact ⟨-p,z-q,by rw [abs_neg,hp],fun i => by simp only [hg];ring⟩

theorem Axis.distance (h : Axis T g) (i j : ℕ) : |g j-g i| = |T.f j-T.f i| := by
  obtain ⟨p,q,hp,hg⟩ := h
  rw [hg,hg,add_sub_add_right_eq_sub,←mul_sub,abs_mul,hp,one_mul]

theorem Axis.order (h : Axis T g) : Monotone g ∨ Antitone g := by
  obtain ⟨p,q,_,hg⟩ := h
  rcases le_total 0 p with hp|hp
  · left
    intro i j hij
    rw [hg,hg]
    exact add_le_add (mul_le_mul_of_nonneg_left (T.mono hij) hp) le_rfl
  right
  intro i j hij
  rw [hg,hg]
  exact add_le_add (mul_le_mul_of_nonpos_left (T.mono hij) hp) le_rfl

theorem Axis.slice (h : Axis T g) (u v : ℝ) : Slice (band g u v) := by
  intro i j k hij hjk hi hk
  rcases h.order with hm|hm
  · exact ⟨hi.1.trans (hm hij),(hm hjk).trans hk.2⟩
  exact ⟨hk.1.trans (hm hjk),(hm hij).trans hi.2⟩

theorem share_nonneg (a n : ℕ) (g : ℕ → ℝ) (u v : ℝ) : 0 ≤ share a n g u v :=
  mass_nonneg ..

theorem share_mono {g' : ℕ → ℝ}
    (h : ∀ i, band g u v i → band g' u' v' i) :
    share a n g u v ≤ share a n g' u' v' :=
  div_le_div_of_nonneg_right (hits_imp fun i _ hi => h i hi) (Nat.cast_nonneg _)

theorem share_sub (h : u' ≤ u) (h' : v ≤ v') :
    share a n g u v ≤ share a n g u' v' :=
  share_mono fun _ hi => ⟨h.trans hi.1,hi.2.trans h'⟩

theorem share_pos (h : 0 < share a n g u v) : ∃ i ∈ bar a n, band g u v i := by
  have hh : 0 < hits (band g u v) a n := pos_of_mul_pos_left
    (by rw [←div_eq_mul_inv];exact h : 0 < hits (band g u v) a n * (n:ℝ)⁻¹)
    (by positivity)
  exact (filter_nonempty_iff.mp (card_pos.mp (Nat.cast_pos.mp hh)))

theorem room.mono (h : room a n g v) (hh : u ≤ v) : room a n g u := by
  obtain ⟨i,hi,hj,hv⟩ := h
  exact ⟨i,hi,hj,hh.trans_lt hv⟩

theorem Axis.inside (h : Axis T g) (h₀ : room a n g v) (hi : i ∈ bar a n)
    (hu : g i < g j) (hv : g j ≤ v) : j ∈ bar a n := by
  obtain ⟨k,hk,hk',hw⟩ := h₀
  obtain ⟨hl,hr⟩ := mem_bar.mp hi
  rcases h.order with hm|hm
  · have h₁ : i < j := lt_of_not_ge fun hh => hu.not_ge (hm hh)
    have h₂ : j < k := lt_of_not_ge fun hh => (hv.trans_lt hw).not_ge (hm hh)
    exact mem_bar.mpr ⟨hl.trans h₁.le,h₂.trans_le hk'⟩
  have h₁ : j < i := lt_of_not_ge fun hh => hu.not_ge (hm hh)
  have h₂ : k < j := lt_of_not_ge fun hh => (hv.trans_lt hw).not_ge (hm hh)
  exact mem_bar.mpr ⟨hk.trans h₂.le,h₁.trans hr⟩

end Directions.BandGap.Lift.Polar
