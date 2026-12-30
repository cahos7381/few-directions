/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.JointPattern
/-!
# A residue test and common period for the competing layer orders
-/

@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology

namespace Directions.BandGap.Lift.Drop.Joint

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n M t k j q p Q b : ℕ} {x y α : ℝ} {f : ℕ → ℕ}

variable {u r : ℕ}

/-- Minimal number of new points required to make q*t divisible by u≥t. -/
def padding (t q u : ℕ) := q*(u-t)%u

theorem padding_dvd (ht : t≤u) : u ∣ q*t + padding t q u := by
  have h : u ∣ q*t+q*(u-t) := by
    rw [← mul_add,Nat.add_sub_of_le ht]
    exact Nat.dvd_mul_left ..
  rw [← Nat.mod_add_div (q*(u-t)) u,←add_assoc] at h
  exact (Nat.dvd_add_left (Nat.dvd_mul_right ..)).mp h

theorem padding_min (ht : t≤u) (hu : 0<u) (h : u ∣ q*t+k) :
    padding t q u ≤ k := by
  have he : padding t q u ≡ k [MOD u] := by
    apply Nat.ModEq.add_left_cancel' (q*t)
    exact (Nat.modEq_zero_iff_dvd.mpr (padding_dvd ht)).trans
      (Nat.modEq_zero_iff_dvd.mpr h).symm
  change padding t q u % u = k % u at he
  rw [Nat.mod_eq_of_lt (show padding t q u < u from Nat.mod_lt _ hu)] at he
  exact he.le.trans (Nat.mod_le ..)

theorem allowed_cut (ht : 0<t) (hq : 0<q) :
    Allowed (q*t) (layerBudget t q-b) u ↔ t≤u ∧ 2*padding t q u+b≤u-t := by
  have hb' := budget_id t hq
  have hn := Nat.mul_pos hq ht
  have hv := Nat.le_mul_of_pos_left t hq
  constructor
  · intro h
    have hu := h.bounds.1
    have htu : t ≤ u := by omega
    obtain ⟨k,hk,hkn,hkm⟩ := h
    have hd : u ∣ q*t+(k*u-q*t) := by
      rw [Nat.add_sub_of_le hkn]
      exact Nat.dvd_mul_left ..
    have hp := padding_min htu (by omega) hd
    have hv := Nat.le_mul_of_pos_left u hk
    rw [Nat.sub_mul,one_mul,mul_assoc] at hkm
    exact ⟨htu,by omega⟩
  rintro ⟨htu,hp⟩
  obtain ⟨k,hk⟩ := padding_dvd (q:=q) htu
  rw [mul_comm u] at hk
  have hk' : 0<k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at hk
    omega
  refine ⟨k,hk',by omega,?_⟩
  rw [Nat.sub_mul,one_mul,mul_assoc]
  omega

/-- No search over the alternative layer count is needed. -/
theorem allowed_iff (ht : 0<t) (hq : 0<q) :
    Allowed (q*t) (layerBudget t q) u ↔ t≤u ∧ 2*padding t q u≤u-t := by
  simpa only [Nat.sub_zero,Nat.add_zero] using (allowed_cut (b:=0) (u:=u) ht hq)

def competitors (t : ℕ) : Finset ℕ :=
  (Finset.Icc (t+1) (cap (t.totient/2))).filter (fun u => u.totient ≤ t.totient)

theorem doubled (ht : 4≤t) : 2*(t.totient/2)=t.totient :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.totient_even (by omega)))

theorem competitor (ht : 4≤t) : u ∈ competitors t ↔ t<u ∧ u.totient≤t.totient := by
  rw [competitors,Finset.mem_filter,Finset.mem_Icc]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,?_⟩
  rintro ⟨hu,hφ⟩
  exact ⟨⟨hu,Eligible.le_cap ⟨by omega,by rwa [doubled ht]⟩⟩,hφ⟩

/-- Common period of all competing residue tests. -/
def period (t : ℕ) := (competitors t).lcm fun u => u / u.gcd t

theorem period_pos (t : ℕ) : 0<period t := by
  apply Nat.pos_of_ne_zero
  rw [period,Finset.lcm_ne_zero_iff]
  intro u hu
  have ht := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
  have hp := Nat.gcd_pos_of_pos_left t (by omega : 0<u)
  exact (Nat.div_pos (Nat.gcd_le_left _ (by omega)) hp).ne'

theorem period_dvd (hr : period t ∣ r) (hu : u ∈ competitors t) : u ∣ r*t := by
  have hd := (Finset.lcm_dvd_iff.mp hr) u hu
  obtain ⟨k,hk⟩ := hd
  rw [hk]
  refine ⟨k*(t/u.gcd t),?_⟩
  calc
    _ = (u/u.gcd t*k)*(u.gcd t*(t/u.gcd t)) := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
    _ = (u.gcd t*(u/u.gcd t))*(k*(t/u.gcd t)) := by ring
    _ = u*(k*(t/u.gcd t)) := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]

theorem padding_period (hr : period t ∣ r) (hu : u ∈ competitors t) :
    padding t (q+r) u = padding t q u := by
  have ht := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
  have hd : u ∣ r*(u-t) := by
    rw [← Nat.dvd_add_right (period_dvd hr hu),←mul_add,Nat.add_sub_of_le (by omega : t≤u)]
    exact Nat.dvd_mul_left ..
  obtain ⟨k,hk⟩ := hd
  rw [padding,padding,add_mul,hk,Nat.add_mul_mod_self_left]

theorem allowed_period (ht : 4≤t) (hq : 0<q) (hr : period t ∣ r)
    (hφ : u.totient≤t.totient) :
    Allowed ((q+r)*t) (layerBudget t (q+r)) u ↔ Allowed (q*t) (layerBudget t q) u := by
  rw [allowed_iff (by omega) (by omega),allowed_iff (by omega) hq]
  rcases lt_trichotomy t u with h|rfl|h
  · rw [padding_period hr ((competitor ht).mpr ⟨h,hφ⟩)]
  · simp [padding]
  simp [not_le.mpr h]

theorem isolation_period (ht : 4≤t) (hq : 0<q) (hr : period t ∣ r) :
    Isolated (q+r) t ↔ Isolated q t := by
  constructor
  · intro h u hu hu'
    by_contra! hφ
    exact (h u ((allowed_period ht hq hr hφ).mpr hu) hu').not_ge hφ
  intro h u hu hu'
  by_contra! hφ
  exact (h u ((allowed_period ht hq hr hφ).mp hu) hu').not_ge hφ

theorem initial (ht : 4≤t) (hr : period t ∣ r) : Isolated (1+r) t := by
  rw [isolation_period ht (by decide) hr]
  intro u hu ht'
  have := hu.bounds.2
  norm_num at this
  omega

theorem all_compete (ht : 4≤t) (hr : period t ∣ r) (hr' : 0<r)
    (hu : u ∈ competitors t) : Allowed (r*t) (layerBudget t r) u := by
  have htu := ((competitor ht).mp hu).1
  rw [allowed_iff (by omega) hr']
  have hp := padding_min htu.le (by omega)
    (show u ∣ r*t+0 by rw [add_zero];exact period_dvd hr hu)
  exact ⟨htu.le,by omega⟩

end Directions.BandGap.Lift.Drop.Joint
