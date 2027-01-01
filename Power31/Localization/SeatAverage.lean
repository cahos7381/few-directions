/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Two.TwoFinish
public import Power31.Scales.ProductInput
public import Power31.Scales.ScaleChoice
public import Power31.Repeated.OneSide

/-!
# Elementary density and selection estimates
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver.Selection

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F G Z U₀ V₀ : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D C S N A d J B W I b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

open Angles Shelves
variable {α β : Type*}

theorem mass_level (ha : 0 < a) (hn : a ≤ N) :
    ∃ s, 0 < s ∧ a*s ≤ N ∧ N ≤ 2*a*s := by
  have h := Nat.div_pos hn ha
  have h₁ := Nat.mod_lt N ha
  have h₂ := Nat.mod_add_div N a
  have h₃ := Nat.le_mul_of_pos_right a h
  exact ⟨N/a,h,Nat.mul_div_le _ _,by rw [mul_assoc];omega⟩

theorem peak [DecidableEq β] {A : Finset α} {V : Finset β} (hv : V.Nonempty)
    (f : α → β) (hf : ∀ x ∈ A, f x ∈ V) :
    ∃ y ∈ V, A.card ≤ V.card*(A.filter fun x => f x=y).card := by
  obtain ⟨y,hy,hmax⟩ := exists_max_image V (fun y => (A.filter fun x => f x=y).card) hv
  refine ⟨y,hy,?_⟩
  rw [mul_comm]
  exact card_le_mul_card_image_of_maps_to (f:=f) hf _ hmax

theorem vote [DecidableEq β] {A : Finset α} {V : Finset β} (hv : V.Nonempty)
    (f : α → Finset β) (hf : ∀ x ∈ A, f x ⊆ V) (hk : ∀ x ∈ A, k ≤ (f x).card) :
    ∃ y ∈ V, k*A.card ≤ V.card*(A.filter fun x => y ∈ f x).card := by
  obtain ⟨y,hy,hmax⟩ := exists_max_image V (fun y => (A.filter fun x => y ∈ f x).card) hv
  have hs : ∑ x ∈ A, (f x).card = ∑ y ∈ V, (A.filter fun x => y ∈ f x).card := by
    calc
      _ = ∑ x ∈ A, ∑ y ∈ V, if y ∈ f x then (1:ℕ) else 0 := by
        apply sum_congr rfl
        intro x hx
        rw [sum_boole]
        exact (congrArg Finset.card (filter_mem_eq_inter.trans (inter_eq_right.mpr (hf _ hx)))).symm
      _ = _ := by rw [sum_comm];simp
  refine ⟨y,hy,?_⟩
  calc
    _ = ∑ _x ∈ A, k := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ x ∈ A, (f x).card := sum_le_sum hk
    _ = _ := hs
    _ ≤ ∑ _y ∈ V, (A.filter fun x => y ∈ f x).card := sum_le_sum hmax
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem large_vote (hp : 0 < P.card) (hd : Dense P d E)
    (f : ℂ × ℂ → Finset ℂ) (hf : ∀ e ∈ E, f e ⊆ P)
    (hk : ∀ e ∈ E, k ≤ (f e).card) (hn : P.card ≤ C*k) :
    ∃ z ∈ P, ∃ F ⊆ E, Dense P (C*d) F ∧ ∀ e ∈ F, z ∈ f e := by
  obtain ⟨z,hz,hg⟩ := vote (card_pos.mp hp) f hf hk
  let F := E.filter fun e => z ∈ f e
  refine ⟨z,hz,F,filter_subset _ _,?_,fun _ he => (mem_filter.mp he).2⟩
  apply hd.trans
  rw [mul_comm C,mul_assoc]
  apply Nat.mul_le_mul_left
  have hk₀ : 0 < k := Nat.pos_of_mul_pos_left (hp.trans_le hn)
  apply Nat.le_of_mul_le_mul_left _ hk₀
  calc
    _ ≤ P.card*F.card := hg
    _ ≤ C*k*F.card := Nat.mul_le_mul_right _ hn
    _ = k*(C*F.card) := by ring

theorem choose_half {A : Finset α} (p : α → Prop) :
    ∃ W ⊆ A, A.card ≤ 2*W.card ∧ ((∀ e ∈ W, p e) ∨ (∀ e ∈ W, ¬p e)) := by
  have h := card_filter_add_card_filter_not (s:=A) p
  by_cases he : A.card ≤ 2*(A.filter p).card
  · exact ⟨_,filter_subset _ _,he,Or.inl fun _ h => (mem_filter.mp h).2⟩
  exact ⟨A.filter fun e => ¬p e,filter_subset _ _,by omega,
    Or.inr fun _ h => (mem_filter.mp h).2⟩

theorem dense_half (hd : Dense P d E) (p : ℂ × ℂ → Prop) :
    ∃ F ⊆ E, Dense P (2*d) F ∧ ((∀ e ∈ F, p e) ∨ (∀ e ∈ F, ¬p e)) := by
  obtain ⟨W,hw,hc,h⟩ := choose_half (A:=E) p
  refine ⟨W,hw,hd.trans ?_,h⟩
  rw [mul_comm 2,mul_assoc]
  exact Nat.mul_le_mul_left _ hc

theorem dense_trim (hd : Dense P d E) (p : ℂ × ℂ → Prop) (h : Saves P (4*d) E p) :
    ∃ F ⊆ E, Dense P (2*d) F ∧ ∀ e ∈ F, p e := by
  obtain ⟨F,hf,hd',h'⟩ := hd.select h h
  exact ⟨F,hf,hd',fun _ he => (h' _ he).1⟩

def Oriented (E F : Finset (ℂ × ℂ)) := F ⊆ E ∨ F ⊆ E.image Prod.swap

theorem Oriented.mono (h : Oriented E F) (hs : G ⊆ F) : Oriented E G :=
  h.imp (hs.trans ·) (hs.trans ·)

theorem Oriented.widen (h : Oriented E F) (hs : E ⊆ G) : Oriented G F :=
  h.imp (·.trans hs) (·.trans (image_mono _ hs))

end Directions.BandGap.Lift.TwoObserver.Selection
