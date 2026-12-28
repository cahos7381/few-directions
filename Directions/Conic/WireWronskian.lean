module

public import Directions.Conic.WireCollide

/-!
# At most one sign change in a scalar solution relative to a positive solution
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}


variable {f g h : ℕ → ℝ} {u₁ u₂ : ℝ}

theorem Rec.minus (hf : Rec f u₁ n) (hg : Rec g u₁ n) : Rec (fun i => f i - g i) u₁ n := by
  intro i hi
  dsimp
  linear_combination hf _ hi - hg _ hi

theorem Rec.restrict (hf : Rec f u₁ n) (hm : m≤n) : Rec f u₁ m :=
  fun i hi => hf i (hi.trans hm)

theorem Rec.wronskian (hf : Rec f u₁ n) (hg : Rec g u₁ n) (hi : i<n) :
    f (i+1)*g i - f i*g (i+1) = f 1*g 0-f 0*g 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    linear_combination g (i+1) * hf i (by omega) - f (i+1) * hg i (by omega) + ih (by omega)

theorem Rec.order (hf : Rec f u₁ n) (hg : Rec g u₁ n) (hp : ∀ i≤n, 0<g i)
    (hw : f 0*g 1≤f 1*g 0) (hij : i≤j) (hj : j≤n) : f i/g i≤f j/g j := by
  induction hij with
  | refl => exact le_rfl
  | @step j _ ih =>
    apply (ih (by omega)).trans
    rw [div_le_div_iff₀ (hp _ (by omega)) (hp _ hj)]
    linarith only [hw,hf.wronskian hg (i:=j) (by omega)]

theorem Rec.orient (hf : Rec f u₁ n) (hg : Rec g u₁ n) (hp : ∀ i≤n, 0<g i) :
    (∀ i j, i≤j → j≤n → 0<f i → 0<f j) ∨ (∀ i j, i≤j → j≤n → 0<f j → 0<f i) := by
  have he (i) (hi : i≤n) : 0<f i/g i ↔ 0<f i := by
    rw [lt_div_iff₀ (hp _ hi),zero_mul]
  rcases le_total (f 0*g 1) (f 1*g 0) with hh|hh
  · exact .inl fun i j hij hj hi =>
      (he j hj).mp (((he i (hij.trans hj)).mpr hi).trans_le (hf.order hg hp hh hij hj))
  right
  intro i j hij hj h'
  have ht := (hf.mult (-1)).order hg hp (by linarith) hij hj
  simp only [neg_one_mul,neg_div,neg_le_neg_iff] at ht
  exact (he i (hij.trans hj)).mp (((he j hj).mpr h').trans_le ht)

def cutsOff (f : ℕ → ℝ) (m k : ℕ) := (range m).filter fun i =>
  ¬ ((0<f i ↔ 0<f (i+k)) ∧ ∀ j≤k, (0<f i ↔ 0<f (i+j)))

theorem Rec.scant (hf : Rec f u₁ n) (hg : Rec g u₁ n) (hp : ∀ i≤n, 0<g i)
    (hm : m+k≤n+1) : (cutsOff f m k).card≤k := by
  have ends (i : ℕ) (hi : i∈cutsOff f m k) : i+k≤n ∧ ¬ (0<f i ↔ 0<f (i+k)) := by
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    have hl := mem_range.mp hi
    have hb : i+k≤n := by omega
    refine ⟨hb,fun he => h ⟨he,fun j hj => ?_⟩⟩
    rcases hf.orient hg hp with hr|hr
    · exact ⟨hr _ _ (by omega) (by omega), fun hh => he.mpr (hr _ _ (by omega) hb hh)⟩
    exact ⟨fun hh => hr _ _ (by omega) hb (he.mp hh),hr _ _ (by omega) (by omega)⟩
  rcases (cutsOff f m k).eq_empty_or_nonempty with ht|ht
  · simp [ht]
  let a := (cutsOff f m k).min' ht
  obtain ⟨ha,he⟩ := ends a (min'_mem _ _)
  have hb : cutsOff f m k ⊆ Ico a (a+k) := by
    intro i hi
    refine mem_Ico.mpr ⟨min'_le _ _ hi,?_⟩
    obtain ⟨hl,hh⟩ := ends i hi
    by_contra! hia
    rcases hf.orient hg hp with hr|hr
    · have hq : 0<f (a+k) := by
        by_contra hq
        exact he ⟨hr _ _ (by omega) ha,fun h => (hq h).elim⟩
      have ht := hr _ _ hia (by omega) hq
      exact hh ⟨hr _ _ (by omega) hl,fun _ => ht⟩
    have hq : 0<f i := by
      by_contra hq
      exact hh ⟨fun h => (hq h).elim,hr _ _ (by omega) hl⟩
    have ht := hr _ _ hia (by omega) hq
    exact he ⟨fun _ => ht,hr _ _ (by omega) ha⟩
  simpa using card_le_card hb

def win {α : Type*} (f : ℕ → α) (i : ℕ) := fun j => f (i+j)

theorem win_dif (f : ℕ → ℝ) (i j : ℕ) : dif (win f i) j=dif f (i+j) := by
  simp only [win,dif,Nat.add_assoc]

theorem clear_many (hf : Rec (dif f) u₁ (r+14)) (hg : Rec g u₁ (r+14))
    (hp : ∀ i≤r+14, 0<g i) :
    ((range r).filter fun i => ¬Clear (win f i)).card≤21 := by
  let h (i : ℕ) := dif f (i+7)-dif f i
  have he : Rec h u₁ (r+7) := by
    have hr := hf.translate (by omega : 7+(r+7)≤r+14)
    have hs : h=(fun i => dif f (7+i)-dif f i) := by ext i;simp [h,Nat.add_comm i 7]
    rw [hs]
    exact hr.minus (hf.restrict (by omega))
  have hb : ((range r).filter fun i => ¬Clear (win f i)) ⊆
      cutsOff (dif f) r 14 ∪ cutsOff h r 7 := by
    intro i hi
    obtain ⟨hi,he'⟩ := mem_filter.mp hi
    by_contra hh
    rw [mem_union,cutsOff,cutsOff,mem_filter,mem_filter] at hh
    have h₁ := not_not.mp fun ha => hh (.inl ⟨hi,ha⟩)
    have h₂ := not_not.mp fun ha => hh (.inr ⟨hi,ha⟩)
    apply he'
    intro hc
    rw [win_dif] at hc
    have hl := (h₁.2 7 (by decide)).mpr hc
    constructor
    · intro j hj
      rw [win_dif]
      exact (h₁.2 _ hj).mp hl
    rw [win_dif,win_dif,win_dif,add_zero]
    by_contra! hn
    have hu := h₂.1.mpr (show 0<h (i+7) from sub_pos.mpr hn.2)
    exact hn.1.not_ge (sub_pos.mp hu).le
  apply (card_le_card hb).trans
  apply (card_union_le ..).trans
  exact Nat.add_le_add (hf.scant hg hp (by omega))
    (he.scant (hg.restrict (by omega)) (fun j hj => hp j (by omega)) (by omega))

end Wiring

end Directions
