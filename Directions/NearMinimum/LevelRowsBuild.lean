module

public import Directions.NearMinimum.LevelRowsWeights

/-!
# Realizing a table of rotations on the given point set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}
namespace Board
variable {e₀ : G × G} {w₀ : Color}
open scoped Pointwise
variable {A' B' Y' X' W' S' : Finset G} {a' b' x' y' z' : G}

variable {U' V' H' M' Q' R' : Finset G} {u' v' m' q' : G}
variable {S₀ E₀ : Finset (G × G)} {K : ℕ}

theorem realize_triple (c : Duo.Parameters P G) (hx : x' ∈ points c)
    (he : e₀ ∈ options (points c)) :
    ∃ a : Tri, a.Proper P ∧ profile c a=e₀ ∧ c.point a.a=x' := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := option_ok he
  have hh {a : G} := (stabilizer_iff (a':=a) (show (points c).Nonempty from ⟨_,hx⟩))
  obtain ⟨x,hx',ex⟩ := (point_mem c _).mp hx
  obtain ⟨y,hy,ey⟩ := (point_mem c _).mp ((hh.mp h₁) _ hx)
  obtain ⟨z,hz,ez⟩ := (point_mem c _).mp ((hh.mp h₂) _ hx)
  refine ⟨⟨x,y,z⟩,⟨hx',hy,hz,?_,?_,?_⟩,?_,ex⟩
  · intro h
    have ht := (ey.symm.trans (congrArg c.point h.symm)).trans ex
    exact h₃ (mul_right_cancel (ht.trans (one_mul _).symm))
  · intro h
    have ht := (ez.symm.trans (congrArg c.point h.symm)).trans ex
    exact h₄ (mul_right_cancel (ht.trans (one_mul _).symm))
  · intro h
    exact h₅ (mul_right_cancel ((ey.symm.trans (congrArg c.point h)).trans ez))
  simp [profile,ex,ey,ez]

theorem pick_indices {α : Type*} [Inhabited α] [DecidableEq α] (S : Finset α) :
    ∃ g : ℕ → α, Set.InjOn g ↑(range S.card) ∧ (range S.card).image g=S := by
  let g (i : ℕ) := if hi : i<S.card then (S.equivFin.symm ⟨i,hi⟩).val else default
  have h (i) (hi : i ∈ range S.card) :
      g i = (S.equivFin.symm ⟨i,mem_range.mp hi⟩).val := dite_eq_left _
  have hu : Set.InjOn g ↑(range S.card) := by
    intro i hi j hj he
    rw [h i hi,h j hj] at he
    exact congrArg Fin.val (S.equivFin.symm.injective (Subtype.ext he))
  refine ⟨g,hu,eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_⟩
  · intro i hi
    rw [h _ hi]
    exact Subtype.property _
  rw [card_image_of_injOn hu,card_range]

theorem from_table (c : Duo.Parameters P G) (hp : General P) (hn : 0<P.card)
    (ht : Table (points c) d K) :
    ∃ I T, Config P I T ∧ I.card=d*P.card ∧ (data P I T).card=K := by
  obtain ⟨S,hs,rfl,rfl⟩ := ht
  let L := S ×ˢ points c
  let _ : Inhabited G := ⟨1⟩
  obtain ⟨g,hg,hg'⟩ := pick_indices L
  let I := range L.card
  have hw (i) (hi : i∈I) : g i ∈ S ×ˢ points c := hg'.subset (mem_image_of_mem g hi)
  have hb (i) : ∃ a : Tri, i∈I → a.Proper P ∧ profile c a=(g i).1 ∧ c.point a.a=(g i).2 := by
    by_cases hi : i∈I
    · obtain ⟨he,hx⟩ := mem_product.mp (hw i hi)
      obtain ⟨a,ha⟩ := realize_triple c hx (hs he)
      exact ⟨a,fun _ => ha⟩
    exact ⟨⟨0,0,0⟩,fun h => (hi h).elim⟩
  choose T ha using hb
  have cfg : Config P I T := by
    refine ⟨hp,fun i hi => (ha _ hi).1,?_⟩
    intro i hi j hj he
    apply hg hi hj
    apply Prod.ext
    · rw [←(ha i hi).2.1,←(ha j hj).2.1,he]
    rw [←(ha i hi).2.2,←(ha j hj).2.2,he]
  have cover (e) (he : e∈S) (x) (hx : x∈points c) :
      ∃ i∈I, profile c (T i)=e ∧ c.point (T i).a=x := by
    obtain ⟨i,hi,hi'⟩ := mem_image.mp (hg'.symm.subset (show (e,x)∈L from mem_product.mpr ⟨he,hx⟩))
    exact ⟨i,hi,by rw [(ha i hi).2.1,hi'],by rw [(ha i hi).2.2,hi']⟩
  have hl : labels c I T=S := by
    apply Subset.antisymm
    · exact image_subset_iff.mpr (fun i hi =>
        (ha i hi).2.1.symm ▸ (mem_product.mp (hw i hi)).1)
    intro e he
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<(points c).card by rwa [points_size])
    obtain ⟨i,hi,h₁,_⟩ := cover e he x hx
    exact mem_image.mpr ⟨_,hi,h₁⟩
  refine ⟨I,T,cfg,by rw [show I=range L.card by rfl,card_range,card_product,points_size],?_⟩
  rw [size,←hl]
  symm
  apply calculated cfg c
  intro e he
  apply Subset.antisymm (starts_sub cfg c)
  intro x hx
  obtain ⟨i,hi,h₁,h₂⟩ := cover e (hl.subset he) x hx
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,h₁⟩,h₂⟩

end Board

end CompleteViews

end Directions
