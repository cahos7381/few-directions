module

public import Directions.NearMinimum.TriangleCapacity

/-!
# One row below n the conic conclusion fails at budget two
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
namespace Config
variable (cfg : Config P I T)
include cfg

theorem extend_point (hp : General (insert p P)) : Config (insert p P) I T where
  gen := hp
  proper i hi := by
    obtain ⟨ha,hb,hc,hd⟩ := cfg.proper _ hi
    exact ⟨mem_insert_of_mem ha,mem_insert_of_mem hb,mem_insert_of_mem hc,hd⟩
  unique := cfg.unique

theorem fresh_count (hp : General (insert p P)) (hf : Fresh P p) :
    (data (insert p P) I T).card=(data P I T).card+I.card := by
  have hn (i) (hi : i ∈ I) : p ∉ (T i).pts := fun h => hf.1 (Tri.mem (cfg.proper i hi) h)
  have he : colors (insert p P) I T = colors P I T ∪ column I T p := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨⟨i,y⟩,hentry,rfl⟩ := mem_image.mp hx
      obtain ⟨hi,hy,hn'⟩ := at_row.mp hentry
      change y ∈ insert p P at hy
      rcases mem_insert.mp hy with hh|h
      · subst y
        exact mem_union_right _ (mem_image_of_mem _ hi)
      exact mem_union_left _ (in_colors hi h hn')
    apply union_subset
    · intro w hw
      obtain ⟨e,he,rfl⟩ := mem_image.mp hw
      obtain ⟨hi,hx,hz⟩ := at_row.mp he
      exact in_colors hi (mem_insert_of_mem hx) hz
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact in_colors hi (mem_insert_self ..) (hn i hi)
  have hd : Disjoint (colors P I T) (column I T p) := by
    apply disjoint_left.mpr
    intro w hw hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨e,he,heq⟩ := mem_image.mp hw
    obtain ⟨hj,hx,hx'⟩ := at_row.mp he
    apply hf.2 _ (cfg.proper _ hi).1
    have hh : fan e.2 (T e.1).a=fan p (T i).a := congrArg Prod.fst heq
    rw [←hh]
    exact code_sub_mem (cfg.proper _ hj).1 hx (Tri.outside hx').1.symm
  have hi : Set.InjOn (fun i => ink (T i) p) ↑I :=
    fun _ h _ h' => (cfg.extend_point hp).fixed_observer h h' (mem_insert_self ..)
      (hn _ h) (hn _ h')
  rw [size,size,he,card_union_of_disjoint hd,column,card_image_of_injOn hi]

end Config

theorem short_one (hn : 8≤n) :
    ∃ P A I T m, Exact P A n 1 m ∧ Config P I T ∧
      I.card=n-1 ∧ (data P I T).card=2*(n-1) ∧ ¬ OnConic P := by
  obtain ⟨I,T,cfg,hi,hc⟩ := OrbitTable.attain (by omega : 7≤n-1) (by omega : 1+2≤n-1)
  let A := RimRows.poly (n-1)
  have hh : 0<n-1 := by omega
  have hu : Phase.UnitSet A := fun _ hx => roots_unit hh hx
  obtain ⟨p,hp,hf⟩ := fresh_open A (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1/2))
    ⟨0,Metric.mem_ball_self (by norm_num)⟩
  rw [Metric.mem_ball,dist_zero_right] at hp
  have hg := Filling.general_fan hu hf.inj
  have hs : A.card=n-1 := card_roots hh
  have he : Exact (insert p A) A n 1 (lines (insert p A)).card := by
    apply exact_of_polygon (subset_insert ..) hg (by rw [card_insert_of_notMem hf.1];omega)
      rfl (by omega) (by omega) (by omega : 3≤n-1) (Subset.refl _) hu
    intro x hx hne
    rwa [(mem_insert.mp hx).resolve_right hne]
  rw [one_mul] at hi hc
  refine ⟨_,_,I,T,_,he,cfg.extend_point hg,hi,?_,?_⟩
  · rw [cfg.fresh_count hg hf,hc,hi,two_mul]
  intro h
  have ha := he.maximal _ (Subset.refl _) (card_le_card (subset_insert ..)) h
  exact hf.1 (ha ▸ mem_insert_self p A)

end CompleteViews

end Directions
