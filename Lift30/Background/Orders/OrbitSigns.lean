module

public import Lift30.Background.Orders.Torsion

/-!
# Counting sign translates by their directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Torsion

variable {ι : Type*} {S T : Finset ι} {x y : ι → ℂ} {p q u v t w : ℂ} {h m : ℕ}

theorem fan_line (ht : ‖t‖ = 1) (ho : ‖p‖ ≠ 1) :
    t - p = fan p t * (conj t - conj p) := by
  have hn : t ≠ p := fun h => ho (h ▸ ht)
  rw [fan,code,←map_sub,div_mul_cancel₀ _ (map_ne_zero _ |>.mpr (sub_ne_zero.mpr hn))]

theorem axis (ht : ‖t‖ = 1) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (he : fan p (-t) = fan p t) : fan p t = code p := by
  have h₁ := fan_line ht ho
  have h₂ := fan_line (show ‖-t‖ = 1 by rw [norm_neg,ht]) ho
  rw [he,map_neg] at h₂
  rw [code,eq_div_iff (by simpa using hp)]
  linear_combination (h₁+h₂)/2

theorem axial (ht : ‖t‖ = 1) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) (ho' : ‖q‖ ≠ 1)
    (hne : p ≠ q) (hd : p*conj q=q*conj p)
    (he : fan p t = fan q t) : fan p t = code p := by
  have h₁ := fan_line ht ho
  have h₂ := fan_line ht ho'
  rw [←he] at h₂
  rw [code,eq_div_iff (by simpa using hp)]
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination p*(h₁-h₂)+(fan p t)*hd

theorem paired_xy (h : rel p q t w) (h' : rel p q (-t) (-w)) :
    t^2-w^2+(p*conj q-q*conj p)*t*w = 0 := by
  unfold rel at h h'
  linear_combination -(h+h')/2

theorem paired_axis (ht : ‖t‖ = 1) (hw : ‖w‖ = 1)
    (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) (ho' : ‖q‖ ≠ 1)
    (hne : p^2 ≠ q^2) (hd : p*conj q=q*conj p)
    (h : rel p q t w) (h' : rel p q (-t) (-w)) : fan p t = code p := by
  have he := paired_xy h h'
  rw [hd,sub_self,zero_mul,zero_mul,add_zero,sub_eq_zero] at he
  have hm := (rel_iff ht hw ho ho').mp h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with rfl|he
  · exact axial ht hp ho ho' (fun e => hne (congrArg (·^2) e)) hd hm
  have hw' : w = -t := by rw [he,neg_neg]
  rw [hw',show fan q (-t) = fan (-q) t by
    rw [fan,fan,show -t-q = -(t- -q) by ring,code_neg]] at hm
  exact axial ht hp ho (by rw [norm_neg];exact ho')
    (fun e => hne (sq_eq_sq_iff_eq_or_eq_neg.mpr (Or.inr e)))
    (by rw [map_neg,mul_neg,neg_mul,hd]) hm

theorem code_parallel (hp : p ≠ 0) (hq : q ≠ 0) :
    code p = code q ↔ p*conj q=q*conj p := by
  rw [code,code,div_eq_div_iff (by simpa using hp) (by simpa using hq)]


open scoped Classical

def reflections (T : Finset ι) (x y : ι → ℂ) (p q : ℂ) :=
  T.filter fun i => fan p (x i) = code p ∨ fan p (x i) = code q ∨
    fan p (-x i) = fan q (-y i)

theorem Sample.free_part (a : Sample T x y p q h) (hs : ¬ Splits p q) :
    (T \ reflections T x y p q).card ≤ 48 := by
  let U := T \ reflections T x y p q
  have b := a.sub (show U ⊆ T from sdiff_subset)
  obtain ⟨u,v,hu,hv,hr⟩ := b.arc.scales
  apply Moves.bound (b.moves hs) _ a.pos hu hv hr
  intro i hi s t hs ht hg
  have he := b.fans i hi
  obtain ⟨hx,hy⟩ := b.units i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
    simp only [one_mul,neg_one_mul] at hg
  · exact ⟨rfl,rfl⟩
  all_goals apply False.elim; apply hn; refine mem_filter.mpr ⟨hi,?_⟩
  · have ho := (rel_iff hx (by rw [norm_neg,hy]) a.off a.off').mp hg
    exact Or.inr (Or.inl (he.trans (axis hy a.nz' a.off' (ho.symm.trans he))))
  · have ho := (rel_iff (by rw [norm_neg,hx]) hy a.off a.off').mp hg
    exact Or.inl (axis hx a.nz a.off (ho.trans he.symm))
  exact Or.inr (Or.inr ((rel_iff (by rw [norm_neg,hx]) (by rw [norm_neg,hy]) a.off a.off').mp hg))

def Distinct (T : Finset ι) (x : ι → ℂ) (p : ℂ) :=
  Set.InjOn (fun i => fan p (x i)) ↑T

theorem Distinct.one (hi : Distinct T x p) (d : ℂ) :
    (T.filter (fun i => fan p (x i) = d)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi' j hj
  obtain ⟨hi',he⟩ := mem_filter.mp hi'
  obtain ⟨hj,he'⟩ := mem_filter.mp hj
  exact hi hi' hj (he.trans he'.symm)

theorem Sample.axial_reflections (a : Sample T x y p q h) (hi : Distinct T x p)
    (hd : p*conj q = q*conj p) : (reflections T x y p q).card ≤ 1 := by
  refine le_trans (card_le_card ?_) (hi.one (code p))
  intro i hi'
  obtain ⟨hi',he⟩ := mem_filter.mp hi'
  refine mem_filter.mpr ⟨hi',?_⟩
  rcases he with he|he|he
  · exact he
  · exact he.trans ((code_parallel a.nz a.nz').mpr hd).symm
  obtain ⟨hx,hy⟩ := a.units i hi'
  exact paired_axis hx hy a.nz a.off a.off' a.ne hd (a.eqn i hi')
    ((rel_iff (by rw [norm_neg,hx]) (by rw [norm_neg,hy]) a.off a.off').mpr he)

def double (T : Finset ι) (x y : ι → ℂ) (p q : ℂ) :=
  T.filter fun i => fan p (-x i) = fan q (-y i)

theorem split_reflections (hi : Distinct T x p) (y : ι → ℂ) (q : ℂ) :
    (reflections T x y p q).card ≤ 2 + (double T x y p q).card := by
  unfold reflections
  rw [filter_or,filter_or]
  exact (card_union_le _ _).trans ((add_le_add (hi.one _) ((card_union_le _ _).trans
    (add_le_add_left (hi.one _) _))).trans (by unfold double;omega))

theorem Sample.limit (a : Sample T x y p q h) {d : ℕ}
    (hc : (reflections T x y p q).card ≤ d) : T.card ≤ 48+d := by
  by_cases hs : Splits p q
  · have := a.two_graphs hs
    omega
  have hu := a.free_part hs
  rw [card_sdiff_of_subset (show reflections T x y p q ⊆ T from filter_subset ..)] at hu
  omega

theorem Sample.by_directions (a : Sample T x y p q h) (hi : Distinct T x p) :
    T.card ≤ 54 := by
  apply a.limit (d := 6)
  refine (split_reflections hi y q).trans ?_
  have hu := a.sub (show double T x y p q ⊆ T from filter_subset ..)
  have hc := hu.neg (fun _ ht => (mem_filter.mp ht).2)
  omega

theorem Sample.axial (a : Sample T x y p q h) (hi : Distinct T x p)
    (hd : p*conj q = q*conj p) : T.card ≤ 49 := a.limit (a.axial_reflections hi hd)

end Torsion

end Directions
