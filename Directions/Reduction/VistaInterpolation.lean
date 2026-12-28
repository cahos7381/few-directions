module

public import Directions.Reduction.JamisonSigned

/-!
# A single real bivariate interpolant with controlled degree on complex sections
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Vista

open scoped Classical
open Wiring Jet Polynomial
variable {P A : Finset ℂ} {x y z p q a b t u v : ℂ} {n m k h : ℕ}
  {W : ℂ → ℝ[X]} {Z F G : ℂ[X]}
variable {Q R : ℝ[X][X]}


def sectionAt (Q : ℝ[X][X]) (Z : ℂ[X]) : ℂ[X] :=
  Q.eval₂ (mapRingHom ofRealHom) Z

def row (x : ℂ) := (track x).map ofRealHom

def Width (k : ℕ) (Q : ℝ[X][X]) :=
  Q.natDegree ≤ k ∧ ∀ Z : ℂ[X], Z.natDegree ≤ 1 → (sectionAt Q Z).natDegree ≤ k

def place (p : ℝ[X]) (x : ℂ) (R : ℝ[X][X]) := C p + (X-C (track x))*R

theorem row_deg (x : ℂ) : (row x).natDegree ≤ 1 :=
  natDegree_map_le.trans (track_deg x)

theorem plain {p : ℝ[X]} (hd : p.natDegree ≤ k) : Width k (C p) := by
  refine ⟨by simp,?_⟩
  intro Z _
  rw [sectionAt,eval₂_C]
  exact natDegree_map_le.trans hd

theorem higher {p : ℝ[X]} (hd : p.natDegree ≤ k+1) (x : ℂ) (hr : Width k R) :
    Width (k+1) (place p x R) := by
  constructor
  · apply (natDegree_add_le _ _).trans
    apply max_le (by simp)
    apply natDegree_mul_le.trans
    have he : (X-C (track x)).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    have hh := hr.1
    omega
  intro Z hz
  unfold place sectionAt
  rw [eval₂_add,eval₂_mul,eval₂_sub,eval₂_C,eval₂_C,eval₂_X]
  apply (natDegree_add_le _ _).trans
  apply max_le (natDegree_map_le.trans hd)
  apply natDegree_mul_le.trans
  have he : (Z - (mapRingHom ofRealHom) (track x)).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le hz (row_deg x))
  rw [add_comm k]
  exact Nat.add_le_add he (hr.2 _ hz)

theorem interpolate (hp : Regular P) (hc : coherent P W)
    (hd : ∀ x ∈ P, (W x).natDegree ≤ k) :
    ∃ Q : ℝ[X][X], Width k Q ∧ ∀ x ∈ P, Q.eval (track x) = W x := by
  induction k generalizing P W with
  | zero =>
    rcases P.eq_empty_or_nonempty with h|⟨a,ha⟩
    · exact ⟨0,by simp [Width,sectionAt],by simp [h]⟩
    exact ⟨_,plain (hd a ha),fun y hy => by rw [eval_C];exact Jet.constant ha hy hc hd⟩
  | succ k ih =>
    rcases P.eq_empty_or_nonempty with h|⟨a,ha⟩
    · exact ⟨0,by simp [Width,sectionAt],by simp [h]⟩
    obtain ⟨S,hs,hd',he⟩ := Jet.step hp ha hc hd
    obtain ⟨R,hr,hw⟩ := ih (subset_regular hp (erase_subset ..)) hs hd'
    refine ⟨_,higher (hd _ ha) a hr,?_⟩
    intro x hx
    rw [place,eval_add,eval_mul,eval_sub,eval_C,eval_C,eval_X]
    by_cases h : x = a
    · simp [h]
    have hx' := mem_erase.mpr ⟨h,hx⟩
    rw [hw _ hx',← he _ hx',add_sub_cancel]

theorem cross (ht : Z.eval t = (row x).eval t) (Q : ℝ[X][X]) :
    (sectionAt Q Z).eval t = (Q.eval (track x)).eval₂ ofRealHom t := by
  induction Q using Polynomial.induction_on with
  | C p =>
    rw [sectionAt,eval₂_C,eval_C,← eval_map];rfl
  | add Q R hQ hR =>
    unfold sectionAt at *
    rw [eval₂_add,eval_add,eval_add,eval₂_add,hQ,hR]
  | monomial n p _ =>
    rw [sectionAt,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,eval_mul,eval_pow,ht,
      eval_mul,eval_pow,eval_X,eval_C,eval₂_mul,eval₂_pow,← eval_map,← eval_map]
    rfl

def Table (P : Finset ℂ) (Q : ℝ[X][X]) :=
  Width (2*deficit P) Q ∧ ∀ x ∈ P, Q.eval (track x) = Jet.weight P x ^ 2

theorem table (hp : Regular P) : ∃ Q, Table P Q := by
  apply interpolate hp (Jet.squares hp)
  intro x hx
  rw [natDegree_pow,weight_degree hp hx]

end Vista

end Directions
