module

public import Lift30.Background.Orders.OrbitTransfer

/-!
# Uniform and parameter-dependent bounds on common directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Directions.Torsion

variable {p q u v : ℂ} {h : ℕ} {A B : Finset ℂ}

/-- Two independent phases. The real determinant of p and q has absolute
value half the norm of the skew expression in the statement. -/
theorem direction_orbit_bound (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) (hq : q ≠ 0) (ho' : ‖q‖ ≠ 1)
    (hd : p^2 ≠ q^2) :
    let S := wheel u p ∩ wheel v q
    let D := p*conj q-q*conj p
    S.Finite ∧ S.ncard ≤ 54 ∧ (D = 0 → S.ncard ≤ 49) ∧
    (2 < ‖D‖ → S.ncard ≤ 50) ∧
    (52 < S.ncard → (∃ r : ℕ, 0 < r ∧ (v/u)^r = 1) ∧ ‖D‖ < 2) ∧
    (Splits p q → S.ncard ≤ 2) := by
  let S := wheel u p ∩ wheel v q
  have hf : S.Finite := (wheels hu hv hp ho hq ho' hd).1
  have ht : (↑hf.toFinset : Set (Submodule ℝ ℂ)) ⊆ S := by simp
  obtain ⟨h,x,y,a,hi,hx,hy⟩ := representative hu hv hp ho hq ho' hd ht
  obtain ⟨hb,hax,hw,hp',hs,_⟩ := bounds a hi hx hy
  have he : S.ncard = hf.toFinset.card := by rw [←Set.ncard_coe_finset,hf.coe_toFinset]
  dsimp only
  rw [he]
  refine ⟨hf,hb,hax,hw,fun hc => ?_,hs⟩
  obtain ⟨hr,h₁⟩ := hp' hc
  refine ⟨⟨(2*h)*2,Nat.mul_pos (Nat.mul_pos (by decide) a.pos) (by decide),?_⟩,h₁⟩
  rw [pow_mul,hr,pow_right_comm,neg_sq,one_pow,one_pow]

theorem direction_orbit_finite (hh : 0 < h) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ha : A ⊆ layer h u) (hb : B ⊆ layer h v)
    (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) (hq : q ≠ 0) (ho' : ‖q‖ ≠ 1)
    (hd : p^2 ≠ q^2) :
    let m := (A.image (fan p) ∩ B.image (fan q)).card
    let D := p*conj q-q*conj p
    m ≤ 54 ∧ (D = 0 → m ≤ 49) ∧ (2 < ‖D‖ → m ≤ 50) ∧
    (52 < m → (v/u)^(2*h) = (-1)^h ∧ ‖D‖ < 2) ∧
    (Splits p q → m ≤ 2) ∧ (Odd h → m ≤ 12) ∧ (¬4 ∣ h → m ≤ 48) := by
  obtain ⟨x,y,a,hi,hx,hy⟩ := vertex_sample hh hu hv ha hb hp ho hq ho' hd
  exact bounds a hi (fun i hit => (mem_layer hh (unit_ne hu)).mp (ha (hx i hit)))
    (fun i hit => (mem_layer hh (unit_ne hv)).mp (hb (hy i hit)))

theorem direction_orbit_roots (hh : 0 < h) (ha : A ⊆ roots h) (hb : B ⊆ roots h)
    (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) (hq : q ≠ 0) (ho' : ‖q‖ ≠ 1)
    (hd : p^2 ≠ q^2) :
    let m := (A.image (fan p) ∩ B.image (fan q)).card
    m ≤ 54 ∧ (Odd h → m ≤ 12) ∧ (¬4 ∣ h → m ≤ 48) := by
  have hs : roots h ⊆ layer h 1 := by
    intro x hx
    exact mem_image.mpr ⟨x,hx,one_mul _⟩
  obtain ⟨hl,_,_,_,_,ht⟩ := direction_orbit_finite hh (norm_one : ‖(1:ℂ)‖ = 1) norm_one
    (ha.trans hs) (hb.trans hs) hp ho hq ho' hd
  exact ⟨hl,ht⟩

end Directions
