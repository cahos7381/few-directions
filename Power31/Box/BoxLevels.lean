/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Box.BoxGeneric
public import Lift30.Incidence.CapSharpCenter

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Box

open Matrix MvPolynomial

/-! Collinearities in generic projections and in coordinate projections. -/

variable {d q : ℕ} {u : Param d} {S A : Finset (Point d q)}

theorem varying (hn : 1 < S.card) : ∃ i : Fin d, ∃ x ∈ S, ∃ y ∈ S, x i ≠ y i := by
  obtain ⟨x,hx,y,hy,he⟩ := one_lt_card.mp hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  exact ⟨i,x,hx,y,hy,hi⟩

theorem in_triple {v : Param d} (hv : Function.Injective (project (q:=q) v))
    (ha : Collinear ℝ (↑(S.image (project v)) : Set ℂ))
    {x y z : Point d q} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hne : x ≠ y) : turn (project v x) (project v y) (project v z) = 0 := by
  by_cases he : x = z
  · simp [he,turn,Directions.det]
  apply (collinear_iff_turn (hv.ne hne) (hv.ne he)).mp
  exact ha.subset (Set.insert_subset (mem_image_of_mem _ hx)
    (Set.insert_subset (mem_image_of_mem _ hy) (Set.singleton_subset_iff.mpr (mem_image_of_mem _ hz))))

theorem same_coordinate (g : Generic u q) (i : Fin d) {x y z : Point d q}
    (he : x ≠ y) (hi : x i = y i)
    (ht : turn (project (level u i) x) (project (level u i) y) (project (level u i) z) = 0) :
    z i = x i := by
  have hne : (project u y).re ≠ (project u x).re := g.clean.ne he.symm
  simp [turn,Directions.det,←hi,sub_ne_zero.mpr hne] at ht
  exact Fin.ext (by exact_mod_cast sub_eq_zero.mp ht)

theorem duplicate (hs : q < S.card) (i : Fin d) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x i = y i :=
  exists_ne_map_eq_of_card_lt_of_maps_to (t:=univ) (f:=fun x : Point d q => x i)
    (by simpa using hs) (fun _ _ => mem_univ _)

theorem Generic.lines (g : Generic u q) (hq : 1 ≤ q) (S : Finset (Point d q)) :
    LineBound (S.image (project u)) q := by
  intro A ha he
  obtain ⟨T,_,rfl⟩ := subset_image_iff.mp ha
  rw [card_image_of_injective _ g.inj]
  by_contra! hs
  obtain ⟨i,a,ha,b,hb,hi⟩ := varying (S:=T) (by omega)
  obtain ⟨x,hx,y,hy,hn,h⟩ := duplicate hs i
  have ht (z) (hz : z ∈ T) : z i = x i :=
    same_coordinate g i hn h (g.triple x y z (in_triple g.inj he hx hy hz hn) _)
  exact hi ((ht a ha).trans (ht b hb).symm)

def slice (S : Finset (Point d q)) (i : Fin d) (c : Fin q) := {x ∈ S | x i = c}

theorem Generic.level_inj (g : Generic u q) (i : Fin d) :
    Function.Injective (project (q:=q) (level u i)) :=
  fun _ _ he => g.clean (by simpa using congrArg Complex.re he)

theorem Generic.level_cap (g : Generic u q) (i : Fin d) (hl : ∀ c, (slice S i c).card ≤ q) :
    LineBound (S.image (project (level u i))) q := by
  intro A ha he
  obtain ⟨T,hT,rfl⟩ := subset_image_iff.mp ha
  rw [card_image_of_injective _ (g.level_inj i)]
  by_contra! hs
  obtain ⟨x,hx,y,hy,hn,h⟩ := duplicate hs i
  have ht : T ⊆ slice S i (x i) := by
    intro z hz
    exact mem_filter.mpr ⟨hT hz,same_coordinate g i hn h
      (in_triple (g.level_inj i) he hx hy hz hn)⟩
  exact hs.not_ge ((card_le_card ht).trans (hl _))

theorem Generic.slice_many (g : Generic u q) (hs : OnConic (S.image (project u)))
    (hn : 2*q < S.card) (i : Fin d) : ∃ c, q < (slice S i c).card := by
  by_contra! hl
  have hg := (g.level_cap i hl).general_of_conic (g.conic S hs _)
    (by rw [card_image_of_injective _ (g.level_inj i)];exact hn)
  apply hn.not_ge
  refine le_trans (b:=2*(univ : Finset (Fin q)).card) ?_ (by simp)
  refine card_le_mul_card_image_of_maps_to (f:=fun x : Point d q => x i)
    (fun _ _ => mem_univ _) 2 ?_
  intro c _
  change (slice S i c).card ≤ 2
  rw [←card_image_of_injective _ (g.level_inj i)]
  apply LineBound.of_general hg _ (image_mono _ (filter_subset ..))
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨⟨0,c.val⟩,1,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  refine ⟨(project u x).re,?_⟩
  change project _ _ = _ • _ + _
  apply Complex.ext <;> simp [show x i = c from (mem_filter.mp hx).2]

end Directions.BandGap.Lift.Box
