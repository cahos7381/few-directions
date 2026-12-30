module

public import Addenda.Counting.Corona28RunnerNarrow

/-!
# Uniqueness of a reduced root away from a complete odd polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {U V X Y C D T S A B : Finset ℂ} {h q k r : ℕ} {a b c d g z x y : ℂ}

theorem pinned_long (s : Solution X T) (f : Alone X b) (hl : LongRun X) (hk : 2≤X.card)
    (t : Solution Y T) (g : Alone Y b) : Y=X := by
  have hn := f.neg_out (unit_ne (s.unit _ f.1))
  have hb : b∉-X := by
    intro h
    obtain ⟨x,hx,he⟩ := mem_neg.mp h
    exact hn (by rw [←he,neg_neg];exact hx)
  by_contra h
  have hh : ({Y,X,-X} : Finset (Finset ℂ)).card=3 := card_eq_three.mpr
    ⟨Y,X,-X,h,fun e => hb (e ▸ g.1),fun e => hb (e ▸ f.1),rfl⟩
  have hc := hl.few (𝓑:={Y,X,-X}) s hk (by
    intro Z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> first | exact t | exact s | exact s.neg)
  omega

/-- A reduced root and a product with a unique representation determine
the entire root, except for a full odd polygon of products. -/
theorem reduced_pin (s : Solution X T) (f : Alone X b) (hr : Reduced X)
    (hn : T≠layer T.card (b^2)) (t : Solution Y T) (g : Alone Y b) : Y=X := by
  have hw := s.width
  have hb : b^2∈T := by rw [pow_two,←s.labels];exact mul_mem_mul f.1 f.1
  have hu := pow_ne_zero 2 (unit_ne (s.unit _ f.1))
  have hk : 2≤X.card := by
    by_contra! h
    have ht := card_pos.mpr (show T.Nonempty from ⟨_,hb⟩)
    have he : T.card=1 := by omega
    apply hn
    apply eq_of_subset_of_card_le _ (by rw [card_layer ht hu])
    intro x hx
    rw [card_le_one_iff.mp he.le hx hb]
    exact (mem_layer ht hu).mpr rfl
  rcases hr.types s hk with hl|⟨q,hq,hq',hs⟩
  · exact pinned_long s f hl hk t g
  have he := layer_ratio hq hs hb hu
  have hc := card_le_card he
  rw [card_layer hq hu] at hc
  have hd : q≠T.card := by
    intro h
    subst q
    exact hn (eq_of_subset_of_card_le he (by rw [card_layer hq hu]))
  have hs' : Narrow T X.card := by unfold Critical.Narrow; rwa [show 2*X.card=q by omega]
  exact narrow_unique s f hs' rfl hr t g

theorem reduced_pinned {𝓑 : Finset (Finset ℂ)} (s : Solution X T) (f : Alone X b)
    (hr : Reduced X) (hn : T≠layer T.card (b^2))
    (hc : ∀ Y∈𝓑, Solution Y T ∧ Alone Y b) : 𝓑.card≤1 :=
  card_le_one.mpr (fun _ hY _ hZ =>
    (reduced_pin s f hr hn (hc _ hY).1 (hc _ hY).2).trans
      (reduced_pin s f hr hn (hc _ hZ).1 (hc _ hZ).2).symm)

theorem orient_of_free (hs : C⊆pairs r) (he : Disjoint C C⁻¹) (hc : C.card=r) :
    Orientation (pairs r) C := by
  have hp : C⁻¹⊆pairs r := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_inv.mp hx
    exact pairs_inv (hs hy)
  have hf : C∪C⁻¹=pairs r := eq_of_subset_of_card_le (union_subset hs hp)
    (by rw [card_union_of_disjoint he,card_inv,hc,pairs_card];omega)
  refine ⟨hs,fun y hy => ?_⟩
  rw [←inverse_iff]
  exact ⟨fun h h' => disjoint_left.mp he h' h,
    fun h => (mem_union.mp (hf.symm.subset hy)).resolve_left h⟩

theorem spray_one (C : Finset ℂ) : spray 1 C=insert 1 C := by
  ext x;rw [mem_spray (by decide),pow_one,mem_insert]

theorem fringe_small (r : ℕ) : fringe 1 r=roots (2*r+1) := by
  rw [fringe,spray_one,pairs,insert_erase (one_mem_roots (by omega))]

theorem pinned_identity :
    Solution X (roots (2*r+1)) ∧ Alone X 1 ↔
    ∃ C∈orientations (pairs r), insert 1 C=X := by
  constructor
  · rintro ⟨s,f⟩
    have hp : 0<2*r+1 := by omega
    have hs : X.erase 1⊆pairs r := by
      intro x hx
      obtain ⟨h,hx⟩ := mem_erase.mp hx
      exact mem_erase.mpr ⟨h,by simpa using s.labels.subset (mul_mem_mul hx f.1)⟩
    refine ⟨_,mem_orientations.mpr (orient_of_free hs ?_ ?_),insert_erase f.1⟩
    · rw [disjoint_left]
      intro x hx hx'
      have hn := unit_ne (s.unit _ (mem_erase.mp hx).2)
      exact (mem_erase.mp hx).1 (f.2 _ (mem_erase.mp hx).2 _
        (mem_erase.mp (inverse_iff.mp hx')).2 (by rw [mul_inv_cancel₀ hn,one_mul]))
    have hh := s.width
    rw [card_roots hp] at hh
    rw [card_erase_of_mem f.1]
    omega
  rintro ⟨C,hC,rfl⟩
  have g := mem_orientations.mp hC
  have h := g.solution (by decide : 0<1)
  rw [fringe_small,spray_one] at h
  refine ⟨h,mem_insert_self ..,?_⟩
  intro x hx y hy he
  rw [one_mul] at he
  rcases mem_insert.mp hx with h|hx
  · exact h
  rcases mem_insert.mp hy with rfl|hy
  · simpa using he
  exact (((g.toggle x (g.sub hx)).mp ((eq_inv_of_mul_eq_one_right he) ▸ hy)) hx).elim

end Directions.Corona
