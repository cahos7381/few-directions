/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenOrbit
public import Odd31.Even.EvenKeys

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

/-- A concrete transversal of the point-orbits of the affine stabilizer. -/
structure MarkList (P S : Finset ℂ) : Prop where
  sub : S ⊆ P
  cover : ∀ x ∈ P, ∃ y ∈ S, pointOrbit P x = pointOrbit P y
  inj : Set.InjOn (pointOrbit P) (↑S : Set ℂ)

theorem MarkList.count (h : MarkList P Q) : orbitCount P = Q.card := by
  unfold orbitCount
  rw [←card_image_of_injOn h.inj]
  congr 1
  apply Subset.antisymm _ (image_mono _ h.sub)
  intro X hX
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
  obtain ⟨y,hy,he⟩ := h.cover _ hx
  exact mem_image.mpr ⟨_,hy,he.symm⟩

namespace FamilyKey

variable {A B : Finset ℝ} {t q : ℝ} {i j m n r s : ℕ}

theorem orbit_neg (h : SymmetricAt P 0) (x : ℂ) : pointOrbit P (-x) = pointOrbit P x := by
  let F := changeAxes (-1) 0 0 (-1) 0 0 (by norm_num)
  have hf (z : ℂ) : F z = - z := by apply Complex.ext <;> simp [F]
  apply pointOrbit_eq.mpr
  refine ⟨F,?_,by rw [hf,neg_neg]⟩
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    rw [hf]
    simpa using h y hy
  rw [card_image_of_injective _ F.injective]

theorem central_doubled (Q : Finset ℂ) : SymmetricAt (doubled Q) 0 :=
  fun z hz => by rw [add_zero,zero_sub];exact neg_doubled hz

theorem zero_unique (hb : Balanced P 0) :
    pointOrbit P 0 = pointOrbit P x ↔ x=0 := by
  refine ⟨?_,fun he => by rw [he]⟩
  intro he
  obtain ⟨F,hF,hx⟩ := pointOrbit_eq.mp he
  exact hx.symm.trans (match_of_balanced hb hb hF).zero

theorem mark_join (hb : Balanced P 0) (hs : Q ⊆ P)
    (hc : ∀ x ∈ P, x≠0 → ∃ y ∈ Q, pointOrbit P x=pointOrbit P y)
    (hi : ∀ F : PlaneMap, Match P P F → ∀ x ∈ Q, ∀ y ∈ Q, F x=y → x=y) :
    MarkList P (insert 0 Q) := by
  refine ⟨insert_subset hb.mem hs,?_,?_⟩
  · intro x hx
    by_cases hn : x=0
    · exact ⟨0,mem_insert_self _ _,by rw [hn]⟩
    obtain ⟨y,hy,he⟩ := hc x hx hn
    exact ⟨y,mem_insert_of_mem hy,he⟩
  intro x hx y hy he
  rcases mem_insert.mp hx with rfl|hx
  · exact ((zero_unique hb).mp he).symm
  rcases mem_insert.mp hy with rfl|hy
  · exact (zero_unique hb).mp he.symm
  obtain ⟨F,hF,hx'⟩ := pointOrbit_eq.mp he
  exact hi F (match_of_balanced hb hb hF) x hx y hy hx'

theorem mark_doubled (hs : Q ⊆ P)
    (hc : ∀ x ∈ P, ∃ y ∈ Q, pointOrbit (doubled P) x=pointOrbit (doubled P) y)
    (hi : ∀ F : PlaneMap, Match (doubled P) (doubled P) F →
      ∀ x ∈ Q, ∀ y ∈ Q, F x=y → x=y) : MarkList (doubled P) (insert 0 Q) := by
  have hb : Balanced (doubled P) 0 :=
    balanced_neg (mem_insert_self ..) (fun _ hz => neg_doubled hz)
  refine mark_join hb (fun _ hx => mem_insert_of_mem (mem_union_left _ (hs hx))) ?_ hi
  intro x hx hn
  rcases core_sign hx hn with hx|hx
  · exact hc x hx
  obtain ⟨y,hy,he⟩ := hc _ hx
  exact ⟨y,hy,(orbit_neg (central_doubled _) x).symm.trans he⟩

theorem mark_card (hA : Pos A) (hQ : ∀ z∈Q, 0 < z.im) :
    (insert 0 (arm A ∪ Q)).card = A.card + Q.card + 1 := by
  have h₀ : (0:ℂ) ∉ arm A ∪ Q := by
    intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨a,ha,he⟩ := mem_image.mp h
      exact smul_ne_zero (hA _ ha).ne' one_ne_zero he
    exact (hQ _ h).false
  have hd : Disjoint (arm A) Q := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    have := hQ _ hx'
    simp at this
  rw [card_insert_of_notMem h₀,card_union_of_disjoint hd,arm_card]

theorem Match.self_axis (h : Match P P F) (ha : Axis P x A)
    (hc : F x=t • x) (hx : A.Nonempty) : |t|=1 := by
  obtain ⟨a,ha',hmax⟩ := A.exists_max_image id hx
  have hp := ha.pos _ ha'
  have ht : t ≠ 0 := fun he => h.ne ha.ne (by rw [hc,he,zero_smul])
  have aux {G : PlaneMap} {u : ℝ} (hh : Match P P G) (hu : G x=u • x) : |u| ≤ 1 := by
    have hs := (ha.scale ha hh hu a hp.ne').mp (by rwa [abs_of_pos hp])
    rw [abs_of_pos hp] at hs
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [mul_one]
    exact hmax _ hs
  have hf : F.symm x=t⁻¹ • x := by
    rw [F.symm_apply_eq,h.smul,hc,smul_smul,inv_mul_cancel₀ ht,one_smul]
  have hh := aux h.symm hf
  rw [abs_inv,inv_le_one₀ (abs_pos.mpr ht)] at hh
  exact (aux h hc).antisymm hh

end FamilyKey

end Directions.Critical
