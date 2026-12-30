module

public import Addenda.Configurations.StableSharp

/-!
# Sharp orders of stability at the largest exceptional counts

Here the strongest cardinal estimates include one fewer exceptional
point than the maximum permitted in the presence of collinear triples.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open LinearBound

variable {P V A : Finset ℂ} {D h m r b : ℕ}

/-- The principal conic is an ellipse. Its trace fills all but
quadratically many positions of an even regular polygon after an affine
change of coordinates. At most linearly many vertices lack their antipodes. -/
theorem direction_regular_stability (hd : 2 ≤ D) (hn : 9000000*D^7 ≤ P.card) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 7*10^29*((D+1)/2)^9*P.card^5 ≤ V.card^7)
    (hm : {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
      L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard ≤ D*P.card)
    (he : ∀ B ⊆ P, (∃ a b c d e f : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
        ∀ z ∈ B, a*z.re^2 + b*z.re*z.im + c*z.im^2 + d*z.re + e*z.im + f = 0) →
      B.card+2*(D-1) ≤ P.card) :
    ∃ (F : ℂ ≃ᵃ[ℝ] ℂ) (A : Finset ℂ) (h : ℕ), 0 < h ∧ Even h ∧ A ⊆ P.image F ∧
      (∀ x ∈ P.image F, x ∈ A ↔ ‖x‖ = 1) ∧ (∀ x ∈ A, x^h = 1) ∧
      (lines A).card = h ∧ A.card+2*(D-1) ≤ P.card ∧ P.card ≤ A.card+2*(D-1)+1 ∧
      h-A.card + 7*(D-1) + D*P.card ≤ (lines P).card + 30*(D-1)^2 + 1 ∧
      (A.filter (fun x => -x ∉ A)).card ≤ 30*(D-1)-6 ∧
      (∀ r : ℕ, 0 < r → ∀ G : ℂ ≃ᵃ[ℝ] ℂ, (∀ x ∈ A, (G x)^r = 1) → h ≤ r) ∧
      (∀ B ⊆ P.image F, OnConic B → 2*D+3 < B.card → B ⊆ A) ∧
      Layered (P.image F) A D h := by
  rw [lines_as_set,Set.ncard_coe_finset] at hm
  obtain ⟨F,A,h,c⟩ := LinearBound.regular hd hs hv hn hm ht he
  have hq := c.budget
  rw [card_sdiff_of_subset c.layer.sub,card_roots c.pos,card_image_of_injective _ F.injective,
    card_lines_affine] at hq
  have hl := c.near
  have hu := c.main.bound
  rw [card_image_of_injective _ F.injective] at hl hu
  refine ⟨F,A,h,c.pos,c.even,c.main.sub,?_,
    fun _ hx => (mem_roots c.pos).mp (c.layer.sub hx),by rw [card_lines,c.layer.card c.pos],
    hl,hu,by omega,by rw [←imbalance_card];exact c.asymmetry,?_,fun _ => c.main.dominates,c⟩
  · intro x hx
    exact ⟨c.main.onCurve x,fun e => by
      by_contra hn
      exact c.main.offCurve _ (mem_sdiff.mpr ⟨hx,hn⟩) e⟩
  intro r hr G hg
  exact OneLayer_minimal c.pos c.layer hr G (image_subset_iff.mpr
    (fun _ hx => (mem_roots hr).mpr (hg _ hx)))

/-- Sharp upper envelope and a lower bound independent of the order. -/
theorem direction_regular_estimates (c : Layered P A D h) :
    let k := D-1
    let E := P \ A
    let t := (E.erase 0).card - k
    let d := (A.filter fun x => -x ∉ A).card
    let M := h+k*A.card+t*d
    k ≤ t+1 ∧ t ≤ k ∧
      M+10*k ≤ (lines P).card+28*k^2 ∧ (lines P).card ≤ M+k^2 ∧
      h-A.card + t*d + 7*k + D*P.card ≤ (lines P).card + 30*k^2 + 1 ∧
      (E.card = 2*D-1 → 0 ∈ E ∧ (∀ x ∈ E, -x ∈ E) ∧ t = k) ∧
      (General P → 0 ∉ P ∧ E.card = 2*k ∧ (∀ x ∈ E, -x ∈ E) ∧ t = k) := by
  dsimp only
  rw [←imbalance_card,card_lines]
  have hl := c.budget
  rw [card_sdiff_of_subset c.layer.sub,card_roots c.pos,card_lines] at hl
  exact ⟨c.data.1,c.data.2.1,c.sandwich.1,c.sandwich.2,hl,c.data.2.2⟩

/-- A gap below Dn forces at least two fewer exceptions than 2D−1. -/
theorem direction_regular_gap (hd : 2 ≤ D) (hn : 9000000*D^7 ≤ P.card) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, Vertex V x) (ht : 7*10^29*((D+1)/2)^9*P.card^5 ≤ V.card^7)
    (hm : (lines P).card + 30*(D-1)^2 + 1 < D*P.card + 7*(D-1)) :
    ∃ B ⊆ P, OnConic B ∧ P.card ≤ B.card + (2*D-3) := by
  by_contra! he
  have h₁ : 7*(D-1) ≤ 30*(D-1)^2 := by
    have : 1 ≤ D-1 := by omega
    nlinarith
  obtain ⟨F,A,h,c⟩ := LinearBound.regular hd hs hv hn (by omega) ht
    (fun B hb hq => by have := he B hb hq;omega)
  have hc := c.budget
  rw [card_image_of_injective _ F.injective,card_lines_affine] at hc
  omega

/-- The same order examples work with or without a centre.
The largest conic subset is unique in both point sets. -/
theorem direction_regular_examples (hd : 2 ≤ D) (hm : D^2+D+2 ≤ m)
    (ht : (r = D*(D-1) ∧ b = 0) ∨ (r = D-1 ∧ b = D-1)) :
    ∃ A P : Finset ℂ, A ⊆ P ∧ A ⊆ roots (4*m) ∧ (roots (4*m) \ A).card = r ∧
      (A.filter (fun x => -x ∉ A)).card = b ∧ (lines A).card = 4*m ∧
      (∀ n, 0 < n → ∀ G : PlaneMap, A.image G ⊆ roots n → 4*m ≤ n) ∧
      General P ∧ (∀ x ∈ A, Vertex A x) ∧
      A.card+2*(D-1) = P.card ∧ A.card+2*(D-1)+1 = (insert 0 P).card ∧
      (innerPoints P).card = 2*(D-1) ∧ (innerPoints (insert 0 P)).card = 2*(D-1)+1 ∧
      (lines P).card+(D-1) = D*P.card ∧
      (lines (insert 0 P)).card+(2*D-1) = D*(insert 0 P).card ∧
      OnConic A ∧ (∀ B ⊆ insert 0 P, A.card ≤ B.card → OnConic B → B = A) := by
  obtain ⟨A,P,M,ha,hr,hb,g,g',h₁,h₂⟩ := order_family hd hm ht
  have hh : 0 < 4*m := by omega
  refine ⟨A,P,g.sub,ha.sub,hr,by rw [←imbalance_card,hb],by rw [card_lines,ha.card hh],
    fun _ hn => OneLayer_minimal hh ha hn,g.gen,g.vertex,g.size.symm,g'.size.symm,
    g.inner,g'.inner,by rw [g.dirs,h₁],by rw [g'.dirs,h₂],?_,g'.maximal⟩
  exact OnEllipse.onConic ⟨AffineEquiv.refl ℝ ℂ,g.circular⟩

end Directions
