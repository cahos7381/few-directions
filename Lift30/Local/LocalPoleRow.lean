/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalPole
/-!
# Coordinates, slopes, and time changes for a fixed row
-/

@[expose] public section
noncomputable section
open Function
open scoped Classical

namespace Directions.BandGap.Lift.Pole

open Projective

variable {K E : Type} [Field K] [NormedField E] {φ : K →+* E}
    {D D' Q Q' : ℤ → K × K} {z z' : OnePoint E}

def V (φ : K →+* E) (z : OnePoint E) (Q : ℤ → K × K) (i : ℤ) :=
  flat z (image φ (Q i))

def Y (φ : K →+* E) (z : OnePoint E) (Q D : ℤ → K × K) (i : ℤ) :=
  corrected z (grad z (image φ (D 0))) (image φ (Q i))

def S (φ : K →+* E) (z : OnePoint E) (D : ℤ → K × K) (j : ℤ) :=
  grad z (image φ (D j)) - grad z (image φ (D 0))

def Regular (φ : K →+* E) (z : OnePoint E) (D : ℤ → K × K) :=
  ∀ j, flat z (image φ (D j)) ≠ 0

theorem regular (hn : ∀ j, D j ≠ 0) (he : ∀ j, ray φ (D j) ≠ z) : Regular φ z D :=
  fun j => flat_ne ((image_ne φ).mpr (hn j)) (he j)

theorem Regular.projective (hr : Regular φ z D) :
    ProjectiveClock φ (fun j => (D j).1) (fun j => (D j).2) (S φ z D) := by
  refine ⟨fun j => flat z (image φ (D j)),1,one_ne_zero,hr,fun i j => ?_⟩
  rw [S,S,sub_sub_sub_cancel_right,grad_diff (hr i) (hr j),image_cross,one_mul,
    ←map_neg]
  apply congrArg φ
  simp only [clockMinor,cross]
  ring

theorem Regular.linked (hr : Regular φ z D) {i l j : ℤ}
    (h : Ray (Q i-Q l) (D j)) :
    Y φ z Q D i-Y φ z Q D l = (V φ z Q i - V φ z Q l)*S φ z D j := by
  have he := h.map φ
  rw [image_sub] at he
  exact link he (hr j) _

theorem Regular.distinct (hr : Regular φ z D) {i l j : ℤ}
    (h : Ray (Q i-Q l) (D j)) : V φ z Q i ≠ V φ z Q l := by
  apply sub_ne_zero.mp
  rw [V,V,← flat_sub,←image_sub]
  obtain ⟨c,hc,he⟩ := h.map φ
  rw [he,flat_smul]
  exact mul_ne_zero hc (hr j)

theorem affine (φ : K →+* E) (z : OnePoint E) (Q D : ℤ → K × K) :
    ∃ a b c d e f : E, ∀ i, (φ (Q i).1,φ (Q i).2) =
      (a*V φ z Q i+b*Y φ z Q D i+c,d*V φ z Q i+e*Y φ z Q D i+f) := by
  obtain ⟨a,b,c,d,he⟩ := coordinates z (grad z (image φ (D 0)))
  exact ⟨a,b,0,c,d,0,fun i => by rw [add_zero,add_zero];exact he (image φ (Q i))⟩

theorem space (φ : K →+* E) (z : OnePoint E) {k : ℤ}
    (h : ∃ c : K, c ≠ 0 ∧ ∀ i, Q' i = c • (Q (i+k) - Q k)) :
    ∃ a b : E, a ≠ 0 ∧ ∀ i, V φ z Q' (i-k) = a*V φ z Q i+b := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨φ c,-φ c * V φ z Q k,(map_ne_zero_iff φ φ.injective).mpr hc,fun i => ?_⟩
  simp only [V,he,sub_add_cancel,image_smul,flat_smul,image_sub,flat_sub]
  ring

theorem time (hr : Regular φ z D) {m : Projective.Matrix K} (hz : z' = action φ m z)
    (hd : ∀ j, Ray (D' j) (act m (D (1+j)))) {e : ℤ → ℤ}
    (hq : ∃ (c : K) (b : K × K), c ≠ 0 ∧ ∀ i, Q' (e i) = c • act m (Q i) + b) :
    (∃ a b : E, a ≠ 0 ∧ ∀ i, V φ z' Q' (e i) = a*V φ z Q i+b) ∧
    (∃ a b : E, a ≠ 0 ∧ ∀ j, S φ z' D' j = a*S φ z D (1+j)+b) := by
  obtain ⟨a,b,ha,hb,hv,hs⟩ := covariance (extend φ m) z
  subst z'
  constructor
  · obtain ⟨c,t,hc,ht⟩ := hq
    refine ⟨φ c*a,flat (action φ m z) (image φ t),
      mul_ne_zero ((map_ne_zero_iff φ φ.injective).mpr hc) ha,fun i => ?_⟩
    rw [V,V,ht,image_add,flat_add,image_smul,flat_smul,←act_extend,action,hv,mul_assoc]
  refine ⟨b,-b*S φ z D 1,hb,fun j => ?_⟩
  have he (l : ℤ) : grad (action φ m z) (image φ (D' l)) =
      grad (action φ m z) (act (extend φ m) (image φ (D (1+l)))) := by
    rw [act_extend]
    exact grad_ray _ ((hd l).map φ)
  rw [S,he,he,add_zero,action,hs _ _ (hr _) (hr _),S,S]
  ring

end Directions.BandGap.Lift.Pole
