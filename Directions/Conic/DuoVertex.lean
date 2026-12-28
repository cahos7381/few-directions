module

public import Directions.Conic.DuoScale

/-!
# Preserving all exposed vertices under a radial perturbation
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open Filter Topology Third

variable {h : ℕ} {x y z : ℂ} {r : ℝ} {A B T S P : Finset ℂ}

def moved (T : Finset ℂ) (r : ℝ) := T.image (r • ·)

def front (A T : Finset ℂ) (r : ℝ) := A ∪ moved T r

def rear (B T : Finset ℂ) (r : ℝ) := insert 0 ((front B T r).image (-·))

theorem unit_pair (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y) : ‖x+y‖ < 2 := by
  have h := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [←normSq_eq_norm_sq,normSq_sub,normSq_eq_norm_sq,normSq_eq_norm_sq,hx,hy] at h
  have ht : ‖x+y‖^2 < 2^2 := by
    rw [←normSq_eq_norm_sq,normSq_add,normSq_eq_norm_sq,normSq_eq_norm_sq,hx,hy]
    linarith
  nlinarith

theorem edge_room (hu : ∀ x ∈ S, ‖x‖ = 1) :
    ∀ᶠ r in near, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖x+y‖ < 1+r := by
  refine (eventually_all_finset S).mpr fun x hx => (eventually_all_finset S).mpr fun y hy => ?_
  by_cases he : x = y
  · exact Eventually.of_forall (fun _ hn => (hn he).elim)
  have h := unit_pair (hu _ hx) (hu _ hy) he
  exact (above (show ‖x+y‖-1 < 1 by linarith)).mono fun t ht _ => by linarith

theorem ball_vertex (hx : x ∈ P) (hz : ‖x+z‖ = r) (h : ∀ y ∈ P, ‖y+z‖ ≤ r) :
    Vertex P x := by
  have hs : convexHull ℝ (P : Set ℂ) ⊆ Metric.closedBall (-z) r := by
    apply convexHull_min _ (convex_closedBall _ _)
    intro t ht
    rw [Metric.mem_closedBall,dist_eq_norm,sub_neg_eq_add]
    exact h t ht
  have he := StrictConvexSpace.sphere_subset_extremePoints_closedBall (-z) r
    (show x ∈ Metric.sphere (-z) r by rwa [Metric.mem_sphere,dist_eq_norm,sub_neg_eq_add])
  exact ⟨subset_convexHull ℝ _ hx,fun _ hy _ hw => he.2 (hs hy) (hs hw)⟩

theorem vertex (hu : ∀ x ∈ S, ‖x‖ = 1) (hr : 0 < r) (hl : r < 1)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖x+y‖ < 1+r)
    (hs : ∀ y ∈ P, y = 0 ∨ y ∈ S ∨ y ∈ moved S r)
    (hd : ∀ y ∈ S, y ∈ P → r • y ∉ P)
    (hx : x ∈ P) (hn : x ≠ 0) : Vertex P x := by
  rcases (hs x hx).resolve_left hn with hx'|hx'
  · refine extreme_of_unit ?_ hx (hu _ hx')
    intro t ht
    rcases hs t ht with rfl|ht|ht
    · simp
    · exact (hu _ ht).le
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu _ hv,mul_one]
    exact hl.le
  obtain ⟨u,hu',rfl⟩ := mem_image.mp hx'
  apply ball_vertex (z := u) (r := 1+r) hx
  · rw [add_comm,←one_smul ℝ u,smul_smul,mul_one,←add_smul,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity),hu _ hu',mul_one]
  intro t ht
  rcases hs t ht with rfl|ht'|ht'
  · rw [zero_add,hu _ hu'];linarith
  · exact (he _ ht' _ hu' (fun e => hd u hu' (e ▸ ht) hx)).le
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ht'
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu _ hv,hu _ hu']
  linarith


theorem moved_norm (hr : 0 < r) (ht : ∀ y ∈ T, ‖y‖ = 1) (hx : x ∈ moved T r) :
    ‖x‖ = r := by
  obtain ⟨t,ht',rfl⟩ := mem_image.mp hx
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,ht _ ht',mul_one]

theorem separate (hr : 0 < r) (hl : r < 1) (ha : ∀ y ∈ A, ‖y‖ = 1)
    (ht : ∀ y ∈ T, ‖y‖ = 1) : Disjoint A (moved T r) :=
  disjoint_left.mpr fun x hx hx' => hl.ne ((moved_norm hr ht hx').symm.trans (ha x hx))

theorem front_card (hr : 0 < r) (hl : r < 1) (ha : ∀ y ∈ A, ‖y‖ = 1)
    (ht : ∀ y ∈ T, ‖y‖ = 1) : (front A T r).card = A.card+T.card := by
  rw [front,card_union_of_disjoint (separate hr hl ha ht),moved,
    card_image_of_injective _ (smul_right_injective ℂ hr.ne')]

theorem front_nz (hr : 0 < r) (ha : ∀ y ∈ A, ‖y‖ = 1)
    (ht : ∀ y ∈ T, ‖y‖ = 1) : 0 ∉ front A T r := by
  intro hx
  rcases mem_union.mp hx with hx|hx
  · exact unit_ne (ha 0 hx) rfl
  exact hr.ne' ((moved_norm hr ht hx).symm.trans norm_zero)

theorem front_inj (hh : 0 < h) (ho : Odd h) (hr : 0 < r) (ha : A ⊆ roots h)
    (ht : T ⊆ roots h) (hd : Disjoint A T) :
    Set.InjOn code ↑(front A T r) := by
  intro x hx y hy he
  have hi := roots_separate hh ho
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact hi (ha hx) (ha hy) he
  · obtain ⟨t,hm,rfl⟩ := mem_image.mp hy
    rw [code_smul _ hr.ne'] at he
    exact False.elim (disjoint_left.mp hd hx ((hi (ha hx) (ht hm) he).symm ▸ hm))
  · obtain ⟨t,hm,rfl⟩ := mem_image.mp hx
    rw [code_smul _ hr.ne'] at he
    exact False.elim (disjoint_left.mp hd hy (hi (ht hm) (ha hy) he ▸ hm))
  obtain ⟨t,hm,rfl⟩ := mem_image.mp hx
  obtain ⟨u,hn,rfl⟩ := mem_image.mp hy
  rw [code_smul _ hr.ne',code_smul _ hr.ne'] at he
  rw [hi (ht hm) (ht hn) he]

theorem front_vertices (hh : 0 < h) (hr : 0 < r) (hl : r < 1) (ha : A ⊆ roots h)
    (ht : T ⊆ roots h) (hd : Disjoint A T)
    (he : ∀ x ∈ roots h, ∀ y ∈ roots h, x ≠ y → ‖x+y‖ < 1+r) :
    ∀ x ∈ front A T r, Vertex (front A T r) x := by
  have hx := front_nz hr (fun _ h => roots_unit hh (ha h)) (fun _ h => roots_unit hh (ht h))
  intro x h
  refine vertex (fun _ h => roots_unit hh h) hr hl he ?_ ?_ h (fun he => hx (he ▸ h))
  · intro z hz
    exact Or.inr (mem_union.mp ((union_subset_union ha (image_mono (r • ·) ht)) hz))
  intro y hy hy' h₁
  have hy₁ : y ∈ A := (mem_union.mp hy').resolve_right (fun h =>
    hl.ne ((moved_norm hr (fun _ h => roots_unit hh (ht h)) h).symm.trans (roots_unit hh hy)))
  have hy₂ : r • y ∈ moved T r := (mem_union.mp h₁).resolve_left (by
    intro hp
    have := roots_unit hh (ha hp)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,roots_unit hh hy,mul_one] at this
    exact hl.ne this)
  obtain ⟨t,ht',he'⟩ := mem_image.mp hy₂
  exact disjoint_left.mp hd hy₁ ((smul_right_injective ℂ hr.ne' he') ▸ ht')


theorem rear_card (hr : 0 < r) (hl : r < 1) (hb : ∀ y ∈ B, ‖y‖ = 1)
    (ht : ∀ y ∈ T, ‖y‖ = 1) : (rear B T r).card = B.card+T.card+1 := by
  have hz : 0 ∉ (front B T r).image (-·) := by
    intro h
    obtain ⟨x,hx,h⟩ := mem_image.mp h
    exact front_nz hr hb ht ((neg_eq_zero.mp h) ▸ hx)
  rw [rear,card_insert_of_notMem hz,card_image_of_injective _ neg_injective,front_card hr hl hb ht]

theorem rear_disjoint (hb : B ⊆ A) (hi : Set.InjOn code ↑(front A T r))
    (hz : 0 ∉ front A T r) : Disjoint (front A T r) (rear B T r) := by
  apply disjoint_left.mpr
  intro x hx hx'
  rcases mem_insert.mp hx' with rfl|hx'
  · exact hz hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
  have hy' : y ∈ front A T r := union_subset_union hb (Subset.refl _) hy
  exact hz (neg_eq_self.mp (hi hx hy' (code_neg _)) ▸ hy')

theorem rear_general (hb : B ⊆ A) (hi : Set.InjOn code ↑(front A T r))
    (hv : ∀ x ∈ front A T r, Vertex (front A T r) x) :
    General (rear B T r) := by
  have hs : front B T r ⊆ front A T r := union_subset_union hb (Subset.refl _)
  have hg : General (insert 0 (front B T r)) := by
    apply Twin.general_add ((convex_general hv).mono hs)
    intro x hx y hy he
    simp only [fan,sub_zero] at he
    exact hi (hs hx) (hs hy) he
  have := hg.image_affine (multiplyBy (-1) (by norm_num))
  simpa only [image_insert,multiplyBy_apply,neg_one_mul,neg_zero,rear,
    show (⇑(multiplyBy (-1) (by norm_num)) : ℂ → ℂ) = (-·) by funext x;simp] using this

end Duo

end Directions
