module

public import Addenda.Counting.Corona28RunnerPin

/-!
# A non-full reduced support is an aperiodic arc
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {U V X Y C D T S A B : Finset ℂ} {h q k r : ℕ} {a b c d g z x y : ℂ}

theorem arc_aperiodic (hk : 0<k) (hg : g≠0) (hd : Distinct g (k+1)) :
    RigidChoice (arc g k) := by
  intro z hz
  obtain ⟨j,hj,he⟩ := mem_arc.mp (hz 1 (mem_arc.mpr ⟨0,hk,pow_zero _⟩))
  rw [mul_one] at he
  by_cases ha : j=0
  · rw [←he,ha,pow_zero]
  obtain ⟨l,hl,hv⟩ := mem_arc.mp (hz _ (mem_arc.mpr ⟨k-j,by omega,rfl⟩))
  rw [←he,←pow_add,Nat.add_sub_of_le hj.le] at hv
  exact (hl.ne (hd.inj hg (by omega) (by omega) hv)).elim

theorem reduced_run (s : Solution X T) (f : Alone X b) (hr : Reduced X)
    (hn : T≠layer T.card (b^2)) : RunForm X X.card := by
  have hw := s.width
  have hb : b^2∈T := by rw [pow_two,←s.labels];exact mul_mem_mul f.1 f.1
  have hu := pow_ne_zero 2 (unit_ne (s.unit _ f.1))
  have ht := card_pos.mpr (show T.Nonempty from ⟨_,hb⟩)
  have hk : 2≤X.card := by
    by_contra! h
    apply hn
    apply eq_of_subset_of_card_le _ (by rw [card_layer ht hu])
    intro x hx
    rw [card_le_one_iff.mp (by omega : T.card≤1) hx hb]
    exact (mem_layer ht hu).mpr rfl
  rcases hr.types s hk with ⟨a,g,ha,hg,hd,he⟩|⟨q,hq,hq',hs⟩
  · exact ⟨a,g,ha,hg,fun i hi hj => hd _ hi (by omega),he⟩
  have he := layer_ratio hq hs hb hu
  have hc := card_le_card he
  rw [card_layer hq hu] at hc
  have hx : q≠T.card := by
    intro h
    subst q
    exact hn (eq_of_subset_of_card_le he (by rw [card_layer hq hu]))
  have hs' : Narrow T X.card := by unfold Critical.Narrow; rwa [show 2*X.card=q by omega]
  obtain ⟨d,hd,-,hg,hs⟩ := narrow_reduced s f hs' rfl hr
  have hv : ‖b^2‖=1 := by rw [norm_pow,s.unit _ f.1,one_pow]
  exact ⟨b,b^2/d,s.unit _ f.1,by rw [norm_div,hv,layer_unit (by omega) hv hd,one_div,inv_one],
    fun _ hi hj => pow_ne_one_of_lt_orderOf hi.ne' (by rwa [hg]),hs⟩

theorem reduced_rigid (s : Solution X T) (f : Alone X b) (hr : Reduced X)
    (hn : T≠layer T.card (b^2)) : RigidChoice T := by
  obtain ⟨a,g,ha,hg,hd,he⟩ := reduced_run s f hr hn
  have hk : 0<X.card := card_pos.mpr ⟨_,f.1⟩
  have ht : T=shift (a^2) (arc g (2*X.card-1)) := by
    have hh := s.labels
    conv at hh => lhs; rw [he,shift_product,arc_products hk]
    exact hh.symm
  rw [ht]
  exact rigid_shift (pow_ne_zero _ (unit_ne ha))
    (arc_aperiodic (by omega) (unit_ne hg) (fun i hi hj => hd _ hi (by omega)))

theorem reduced_choice (s : Solution X T) (f : Alone X b) (hr : Reduced X) :
    T=layer T.card (b^2) ∨ RigidChoice T ∧ RunForm X X.card ∧
      ∀ Y, Solution Y T → Alone Y b → Y=X := by
  by_cases hn : T=layer T.card (b^2)
  · exact .inl hn
  exact .inr ⟨reduced_rigid s f hr hn,reduced_run s f hr hn,
    fun _ => reduced_pin s f hr hn⟩

end Directions.Corona
