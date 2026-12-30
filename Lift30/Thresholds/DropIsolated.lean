/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropMinimum
/-!
# The finite uniqueness criterion for a complete family of layers
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona
variable {q t u d : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

/-- Condition (U). Every larger feasible order has strictly larger totient. -/
def Isolated (q t : ℕ) : Prop :=
  ∀ u, Allowed (q*t) ((2*q-1)*t) u → t < u → t.totient < u.totient

theorem Minimum.isolated (h : Minimum q t d) : Isolated q t := by
  obtain ⟨u,hu,hd,_⟩ := h.optimal
  have he := h.unique hu hd.ge
  intro v hv hv'
  by_contra! hh
  rw [he] at hd
  exact hv'.ne' (h.unique hv (by omega))

theorem Isolated.eq_order (h : Isolated q t) (hq : 0<q)
    (ha : Allowed (q*t) ((2*q-1)*t) u) (hd : u.totient ≤ t.totient) : u=t := by
  have hm := ha.bounds.1
  have := Nat.le_mul_of_pos_left t hq
  rw [Nat.sub_mul,one_mul,mul_assoc] at hm
  exact le_antisymm (not_lt.mp fun hu => (h u ha hu).not_ge hd) (by omega)

theorem Isolated.optimal (h : Isolated q t) (hq : 0<q) (hd : 2*d=t.totient) :
    Stair.Optimal (q*t) ((2*q-1)*t) d := by
  refine ⟨t,⟨q,hq,le_rfl,le_rfl⟩,hd,?_⟩
  intro u hu
  by_cases hm : u.totient ≤ t.totient
  · exact (h.eq_order hq hu hm) ▸ le_rfl
  omega

variable [FiniteDimensional ℚ K]

theorem Isolated.ellipse (h : Isolated q t) (hq : 0 < q) (hev : Even t)
    (hg : General P) (hp : Over K P) (he : EllipseOrCentre P)
    (hn : P.card = q*t) (hm : (lines P).card ≤ (2*q-1)*t)
    (hb : (lines P).card + 7 ≤ 2*P.card) (hd : 2*Module.finrank ℚ K ≤ t.totient) :
    OnEllipse P := by
  rcases he.cases with hu | ⟨p,hp',hf⟩
  · exact hu
  obtain ⟨l,s,hs,ht⟩ := centred_cyclic hg hp' hf hb
  obtain ⟨⟨j,hj⟩,hl,ho,hn'⟩ := hs.parameters
  have hb' : (lines P).card+s = 2*(l*s) := by rw [ht,dir_add hl]
  have hz : l*s = 2*(j*s) := by rw [hj,add_mul];omega
  have hu := Nat.mul_le_mul_right s (show 1≤j by omega)
  rw [one_mul] at hu
  obtain ⟨hw,w,hw',ha⟩ := hp.pattern_order hs
  have hφ := Nat.le_of_dvd (by have := Module.finrank_pos (R:=ℚ) (M:=K);omega :
    0 < 2*Module.finrank ℚ K) (degree_dvd K (by omega) hw' ha)
  rw [hz,show 2*(2*(j*s)) = 4*(j*s) by omega] at hφ
  obtain ⟨r,hr,h₁,h₂⟩ := Stair.replace (by have := ho.pos;omega : 0<j*s)
  have ha' : Allowed (q*t) ((2*q-1)*t) r := ⟨1,by decide,by omega,by omega⟩
  obtain ⟨v,hv⟩ := hev.mul_left q
  have heq := h.eq_order hq ha' (h₂.trans (hφ.trans hd))
  have := Nat.le_mul_of_pos_left t hq
  omega

theorem Isolated.full (h : Isolated q t) (hq : 0 < q) (ht : 7 ≤ t) (hev : Even t)
    (hg : General P) (hp : Over K P) (he : EllipseOrCentre P)
    (hn : P.card = q*t) (hm : (lines P).card ≤ (2*q-1)*t)
    (hd : 2*Module.finrank ℚ K ≤ t.totient) : ∃ F, Full P K q t F := by
  have hl := Nat.le_mul_of_pos_left t hq
  have hm' := hm
  rw [Nat.sub_mul,one_mul,mul_assoc] at hm'
  have hb : (lines P).card + 7 ≤ 2*P.card := by omega
  have hc := h.ellipse hq hev hg hp he hn hm hb hd
  obtain ⟨F,u,j,hu,hφ,hunit,hex,hs,hc',hper⟩ := hp.ellipse_data hc (by omega)
  have hp' := Module.finrank_pos (R:=ℚ) (M:=K)
  have hd' := Nat.le_of_dvd (by omega : 0 < 2*Module.finrank ℚ K) hφ
  have hj : 0 < j := by
    by_contra! hj
    rw [show j=0 by omega,zero_mul] at hs
    omega
  have ha : Allowed (q*t) ((2*q-1)*t) u :=
    ⟨j,hj,by omega,(show (2*j-1)*u ≤ (lines P).card by
      rw [Nat.sub_mul,one_mul,mul_assoc];omega).trans hm⟩
  have heq := h.eq_order hq ha (hd'.trans hd)
  subst u
  refine ⟨F,hn,?_,ht,hev,by omega,?_,hunit,hex,hper (by omega)⟩
  · rw [Nat.sub_mul,one_mul,mul_assoc];omega
  apply hp.admissible F (by omega) hex.periodic (Subset.refl _)
  rw [card_codes_affine,←card_lines]
  have := directions_pos (P:=P) (by omega)
  omega

/-- Uniform form of (U) for all layer counts at most a fixed integer. -/
theorem isolated_minima (h : Rank.Projection.Exclusion) (k : ℕ) :
    ∃ N : ℕ, ∀ t : ℕ, N ≤ t → Even t → ∀ p : ℕ, 0 < p → p ≤ k+1 → Isolated p t →
      Minimum p t (t.totient/2) ∧
      ∀ (P : Finset ℂ) (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K],
        General P → Over K P → P.card = p*t → (lines P).card ≤ (2*p-1)*t →
        2*Module.finrank ℚ K ≤ t.totient → ∃ F, Full P K p t F := by
  have hc := edge_less (by omega : 0 < k+1)
  obtain ⟨N,hN⟩ := h.minimum hc
  obtain ⟨M,hM⟩ := h.ellipse hc
  refine ⟨max 7 (max N M),?_⟩
  intro t ht hev p hp hq hu
  have hb := edge_bound (t:=t) hp hq
  have hf := Nat.le_mul_of_pos_left t hp
  have hfit := Nat.mul_le_mul_right t (show p ≤ 2*p-1 by omega)
  obtain ⟨hl,hfr,hv,he,ho⟩ := hN _ _ (by omega) hfit hb
  have hd : 2*(t.totient/2) = t.totient := Nat.mul_div_cancel' (even_iff_two_dvd.mp
    (Nat.totient_even (by omega)))
  have hd' := ho.eq (hu.optimal hp hd)
  rw [hd'] at hl hfr hv he ho
  have hs : ∀ (P : Finset ℂ) (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K],
        General P → Over K P → P.card = p*t → (lines P).card ≤ (2*p-1)*t →
        2*Module.finrank ℚ K ≤ t.totient → ∃ F, Full P K p t F := by
    intro P K hK hg hP hn hm hφ
    have hr := hM P hg (by omega) (by rw [hn];exact (Nat.cast_le.mpr hm).trans hb)
    exact hu.full hp (by omega) hev hg hP hr hn hm hφ
  refine ⟨⟨hd',hl,hfr,hv,he,ho,fun ha hm => hu.eq_order hp ha (by omega),?_⟩,hs⟩
  intro P K hK hg hP hn hφ hm
  obtain ⟨_,hF⟩ := hs P K hg hP hn hm (by omega)
  exact hF.directions

end Directions.BandGap.Lift.Drop
