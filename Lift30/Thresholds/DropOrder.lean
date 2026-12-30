/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropBound
/-!
# Below the previous step all occupied layers are complete
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical Topology

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona

variable {n d m k t q j : ℕ} {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
    {P : Finset ℂ}

theorem Narrow.ellipse (h : Narrow k P.card (Module.finrank ℚ K))
    (hk : 0 < k) (hp : Over K P) (hg : General P)
    (he : EllipseOrCentre P) (hm : (lines P).card + 7 ≤ 2*P.card) :
    OnEllipse P := by
  rcases he.cases with hu | ⟨p,hp',hf⟩
  · exact hu
  obtain ⟨q,t,hs,ht⟩ := centred_cyclic hg hp' hf hm
  obtain ⟨⟨j,hj⟩,hq,ho,hn⟩ := hs.parameters
  have hb : (lines P).card+t = 2*(q*t) := by rw [ht,dir_add hq]
  have hz : q*t = 2*(j*t) := by rw [hj,add_mul];omega
  have hu := Nat.mul_le_mul_right t (show 1≤j by omega)
  rw [one_mul] at hu
  obtain ⟨hw,w,hw',ha⟩ := hp.pattern_order hs
  have hd := Nat.le_of_dvd (by have := Module.finrank_pos (R:=ℚ) (M:=K);omega :
    0 < 2*Module.finrank ℚ K) (degree_dvd K (by omega) hw' ha)
  rw [hz,show 2*(2*(j*t)) = 4*(j*t) by omega] at hd
  obtain ⟨r,hr,h₁,h₂⟩ := Stair.replace (by have := ho.pos;omega : 0<j*t)
  exact ((h r ((show P.card ≤ r by omega).trans (Nat.le_mul_of_pos_left r hk))
    (by omega)).not_ge (h₂.trans hd)).elim

theorem Narrow.balance (h : Narrow k n d) (hk : 0 < k) (hn : 0 < n)
    (hm : (m:ℝ) ≤ edge (k+1)*n) (hb : m + 7 ≤ 2*n)
    (hp : 0 < d) (hd : t.totient ∣ 2*d)
    (hu : n ≤ j*t) (he : m+t = 2*(j*t)) :
    n = (k+1)*t ∧ m+t = 2*n ∧ n = j*t ∧ Even t ∧ 2*d = t.totient := by
  have hj : 0 < j := by
    by_contra! h₀
    rw [show j = 0 by omega,zero_mul] at hu
    omega
  have hw : Allowed n (Arithmetic.budget (edge (k+1)) n) t :=
    ⟨j,hj,hu,(show (2*j-1)*t ≤ m by
      rw [Nat.sub_mul,one_mul,mul_assoc];omega).trans (Nat.le_floor hm)⟩
  have h₂ : t ≤ 2*n := by have := Nat.le_mul_of_pos_left t hj;omega
  have hs : n = (k+1)*t := by
    rcases Stair.left hk (edge_one (by omega)) le_rfl hn hw with hx|hx
    · exact ((h t hx h₂).not_ge (Nat.le_of_dvd (by omega) hd)).elim
    exact hx.2
  have hf : m + t ≤ 2*n := by
    have h₁ : (n:ℝ) = (k+1:ℕ)*(t:ℝ) := by exact_mod_cast hs
    have h₃ : (n:ℝ)/(k+1:ℕ) = t :=
      (div_eq_iff (by positivity)).mpr (by rw [mul_comm];exact h₁)
    unfold edge at hm
    rw [sub_mul,one_div,inv_mul_eq_div,h₃] at hm
    exact_mod_cast (show (m:ℝ)+t ≤ 2*n by linarith)
  exact ⟨hs,by omega,by omega,h.strict hk hs hd hp⟩

structure Full (P : Finset ℂ) (K : IntermediateField ℚ ℝ) (q t : ℕ) (F : PlaneMap) : Prop where
  size : P.card = q*t
  directions : (lines P).card = (2*q-1)*t
  large : 7 ≤ t
  even : Even t
  degree : 2*Module.finrank ℚ K = t.totient
  admissible : Admissible K t
  unit : UnitSet (P.image F)
  exact : Exact (codes (P.image F)) t
  periodic : Periodic (P.image F) t

theorem Narrow.full (h : Narrow k P.card (Module.finrank ℚ K))
    (hk : 0 < k) (hp : Over K P) (hg : General P) (he : EllipseOrCentre P)
    (hm : ((lines P).card:ℝ) ≤ edge (k+1)*P.card)
    (hb : (lines P).card + 7 ≤ 2*P.card) :
    ∃ t F, Full P K (k+1) t F := by
  obtain ⟨F,t,j,ht,hd,hu,hx,hl,hb',hf⟩ :=
    hp.ellipse_data (h.ellipse hk hp hg he hb) (by omega)
  obtain ⟨hn,hm',hn',ht',hd'⟩ := h.balance hk (by omega) hm hb Module.finrank_pos hd hl hb'
  refine ⟨t,F,hn,?_,by omega,ht',hd',?_,hu,hx,hf hn'⟩
  · rw [Nat.sub_mul,one_mul,mul_assoc,←hn]
    omega
  apply hp.admissible F (by omega) hx.periodic (Subset.refl _)
  rw [card_codes_affine,←card_lines]
  have := directions_pos (P:=P) (by omega)
  omega

theorem full (h : Rank.Projection.Exclusion) (hk : 0 < k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (P : Finset ℂ) (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K],
      General P → Over K P → N ≤ P.card →
      ((lines P).card:ℝ) ≤ edge (k+1)*P.card →
      height P.card (Module.finrank ℚ K) ≤ 1/(k:ℝ) - ε →
      ∃ t F, Full P K (k+1) t F := by
  have hc := edge_less (by omega : 0<k+1)
  obtain ⟨N,hN⟩ := h.ellipse hc
  obtain ⟨M,hM⟩ := Rank.Projection.seven hc
  obtain ⟨L,hL⟩ := eventually_atTop.1 (narrow hk hε)
  refine ⟨max N (max M L),?_⟩
  intro P K hK hg hp hn hm hd
  exact (hL _ (by omega) _ hd).full hk hp hg (hN P hg (by omega) hm) hm
    (hM _ _ (by omega) hm)

end Directions.BandGap.Lift.Drop
