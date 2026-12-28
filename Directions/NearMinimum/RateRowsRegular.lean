module

public import Directions.NearMinimum.RateRowsPool

/-!
# Realizing every admissible ordinary count
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Rates

open scoped Classical Pointwise
open Board
variable {G : Type*} [CommGroup G] [DecidableEq G] {p q s g k n m d r t K B : ℕ}
    {A W X V H Y U R F M N : Finset G} {a b x y z u v w : G}
variable {X W H V C Y A Z : Finset ℂˣ} {a b c x y u v z : ℂˣ} {h l j i D : ℕ}

theorem enough_points (hm : 0<m) (hx : X⊆cyc m)
    (f : FullShape X W V H) (ht : m+6<2*X.card) : W=cyc m := by
  have hg := cyc_group hm
  apply Subset.antisymm ((subset_prod f).trans ((mul_subset_mul hx hx).trans hg.mul_self.subset))
  intro z hz
  by_contra hw
  have h₁ := few_reps square_bound_units f hw
  have h₂ : (X.filter (fun x => z/x ∉ X)).card ≤ (cyc m \ X).card :=
    card_le_card_of_injOn (z / ·) (fun _ h =>
      mem_sdiff.mpr ⟨hg.div_mem hz (hx (mem_filter.mp h).1),(mem_filter.mp h).2⟩)
      (fun _ _ _ _ he => div_right_inj.mp he)
  have h₄ := (card_le_card hx).trans_eq (cyc_card hm)
  have h₃ := card_filter_add_card_filter_not (s:=X) (fun x => z/x ∈ X)
  rw [card_sdiff_of_subset hx,cyc_card hm] at h₂
  omega

theorem all_above (hg : 0<g) (hh : 0<h) (hx : X⊆cyc (g*h))
    (o : Ringed X (cyc g)) (f : FullShape X W V (cyc g))
    (hb : cyc h ⊆ restricted (powerSet X g)) : W=cyc (g*h) := by
  have hm := Nat.mul_pos hg hh
  apply Subset.antisymm ((subset_prod f).trans
    ((mul_subset_mul hx hx).trans (cyc_group hm).mul_self.subset))
  intro z hz
  apply distinct_covered o f
  rw [cyc_card hg]
  apply hb
  rw [←cyc_power hg hh]
  exact mem_image_of_mem _ hz

theorem choose_basis (hg : 3≤g) (hl : s≤h) (hu : h<2*s) (hn : 49≤g*s) :
    ∃ Y ⊆ cyc h, Y.card=s ∧ (7≤g ∨ cyc h ⊆ restricted Y) := by
  have hp : 0<h := by omega
  by_cases hw : 7≤g
  · obtain ⟨Y,hy,hc⟩ := exists_subset_card_eq (show s≤(cyc h).card by rwa [cyc_card hp])
    exact ⟨Y,hy,hc,Or.inl hw⟩
  have := Nat.mul_le_mul_right s (show g≤6 by omega)
  obtain ⟨Y,hy,hc,hb⟩ := basis (by omega) hl hu
  exact ⟨Y,hy,hc,Or.inr hb⟩

theorem realize_regular (hg : 3≤g) (hl : s≤h) (hu : h<2*s) (hn : 49≤g*s)
    (hd : d≤choices g) :
    ∃ X : Finset ℂˣ, X.card=g*s ∧ X⊆cyc (g*h) ∧ (∀ x∈coords X, ‖x‖=1) ∧ Table X d (d*(g*h)) := by
  have hg' : 0<g := by omega
  have hh : 0<h := by omega
  have hm := Nat.mul_pos hg' hh
  obtain ⟨Y,hy,hc,hb⟩ := choose_basis hg hl hu hn
  obtain ⟨X,hx,o,he,hk⟩ := pull hg' hh hy
  rw [hc] at hk
  have hx' : X.Nonempty := card_pos.mp (by omega)
  refine ⟨X,hk,hx,cyc_unit hm hx,select_table hx' o.group o.acts (by rwa [cyc_card hg']) ?_⟩
  intro e he'
  have f := pool_shape hx' o.group o.acts he'
  apply Eq.trans _ (cyc_card hm)
  apply congrArg Finset.card
  rcases hb with hb|hb
  · apply enough_points hm hx f
    have ht := Nat.mul_le_mul_left g (show h+1≤2*s from hu)
    rw [mul_add,mul_one,mul_left_comm g 2] at ht
    omega
  exact all_above hg' hh hx o f (by rwa [he])

theorem realize_normal (hd : 0<d) (hn : 49≤n) (hc : K+4≤(d+1)*n)
    (hr : regularCost n d K) :
    ∃ X : Finset ℂˣ, X.card=n ∧ (∀ x∈coords X, ‖x‖=1) ∧ Table X d K := by
  obtain ⟨m,g,h₀,rfl,hg,⟨s,rfl⟩,⟨h,rfl⟩,hh⟩ := hr
  have hl : s≤h := Nat.le_of_mul_le_mul_left h₀ (by omega)
  have hu : h<2*s := by
    by_contra! h'
    have h₁ := Nat.mul_le_mul_left g h'
    rw [mul_left_comm g 2] at h₁
    have h₂ := Nat.mul_le_mul_left d h₁
    rw [mul_left_comm d 2] at h₂
    rw [add_one_mul] at hc
    have h₃ := Nat.le_mul_of_pos_left (g*s) hd
    omega
  obtain ⟨X,hx,_,hu',ht⟩ := realize_regular hg hl hu hn hh
  exact ⟨X,hx,hu',ht⟩

end CompleteViews.Rates

end Directions
