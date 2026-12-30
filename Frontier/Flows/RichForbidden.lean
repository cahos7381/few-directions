/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichRatio

/-!
# A finite rational test for energy in a local drawing
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P Q U : Finset ℂ} {K n L M C B s b t u : ℕ} {d x y : ℂ}

open Dilations

def ratios (L : ℕ) : Finset ℝ :=
  ((range L ×ˢ range L ×ˢ range L).image fun u =>
    ((u.1:ℝ)-u.2.1)/((u.1:ℝ)-u.2.2)) \ {0,1}

def Free (P : Finset ℂ) (V : Finset ℝ) : Prop :=
  ∀ a ∈ V, ∀ x ∈ P, ∀ y ∈ P, x ≠ y → combine (1-a) a (x,y) ∉ P

theorem Free.mono {V : Finset ℝ} (h : Free P V) (hs : A ⊆ P) : Free A V :=
  fun a ha x hx y hy he hz => h a ha x (hs hx) y (hs hy) he (hs hz)

theorem ratios_ne {a : ℝ} (ha : a ∈ ratios L) : a ≠ 0 ∧ a ≠ 1 := by
  have hh := (mem_sdiff.mp ha).2
  simpa using hh

theorem rational_ratios {a : ℝ} (ha : a ∈ ratios L) : ∃ r : ℚ, (r : ℝ) = a := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp (mem_sdiff.mp ha).1
  exact ⟨((u.1 : ℚ)-u.2.1)/((u.1 : ℚ)-u.2.2),by push_cast;rfl⟩

theorem Free.translate_bound (h : Free A (ratios L)) (hd : d ≠ 0)
    (ht : ∀ j : ℕ, j < L → j • d ∈ A-A) :
    L*A.card ≤ 2*(2 • A - 1 • A).card := by
  let f : ℕ × ℂ → ℂ := fun p => p.1 • d + p.2
  have hf : ∀ p ∈ range L ×ˢ A, f p ∈ 2 • A - 1 • A := by
    intro p hp
    obtain ⟨hj,hx⟩ := mem_product.mp hp
    obtain ⟨y,hy,z,hz,he⟩ := mem_sub.mp (ht _ (mem_range.mp hj))
    rw [two_smul ℕ,one_smul]
    refine mem_sub.mpr ⟨_,mem_add.mpr ⟨_,hy,_,hx,rfl⟩,_,hz,?_⟩
    dsimp [f]
    rw [←he]
    abel
  rw [←card_range L,←card_product]
  apply card_le_mul_card_image_of_maps_to hf
  intro w _
  let T := (range L ×ˢ A).filter fun p => f p=w
  have hr (p : ℕ × ℂ) (hp : p ∈ T) : p.1 ∈ range L ∧ p.2 ∈ A :=
    mem_product.mp (mem_filter.mp hp).1
  have he (p : ℕ × ℂ) (hp : p ∈ T) : p.2 = w - (p.1:ℝ) • d := by
    rw [Nat.cast_smul_eq_nsmul,←(mem_filter.mp hp).2]
    dsimp [f]
    abel
  have hi : Set.InjOn (fun p : ℕ × ℂ => (p.1:ℝ)) ↑T := by
    intro p hp q hq h'
    change (p.1:ℝ)=q.1 at h'
    exact Prod.ext (Nat.cast_injective (R:=ℝ) h') (by rw [he p hp,he q hq,h'])
  change T.card ≤ 2
  by_contra! hb
  obtain ⟨i,hi',j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp hb
  have h₁ := hi.ne hi' hj hij
  have h₂ := hi.ne hi' hk hik
  have h₃ := hi.ne hj hk hjk
  let a := ((i.1:ℝ)-j.1)/((i.1:ℝ)-k.1)
  have hn : (i.1:ℝ)-k.1 ≠ 0 := sub_ne_zero.mpr h₂
  have ha : a ∈ ratios L := by
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨(i.1,j.1,k.1),mem_product.mpr
      ⟨(hr _ hi').1,mem_product.mpr ⟨(hr _ hj).1,(hr _ hk).1⟩⟩,rfl⟩,?_⟩
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨div_ne_zero (sub_ne_zero.mpr h₁) hn,fun h' =>
      h₃ (sub_right_injective ((div_eq_one_iff_eq hn).mp h'))⟩
  have hu : i.2 ≠ k.2 := by
    intro h'
    rw [he i hi',he k hk] at h'
    exact h₂ (smul_left_injective ℝ hd (sub_right_injective h'))
  have ht' : combine (1-a) a (i.2,k.2) = j.2 := by
    dsimp only [combine]
    rw [he i hi',he j hj,he k hk,smul_sub,smul_sub,smul_smul,smul_smul]
    have hs : (1-a)*(i.1:ℝ)+a*k.1 = j.1 := by
      have hx : a*((i.1:ℝ)-k.1) = (i.1:ℝ)-j.1 := div_mul_cancel₀ _ hn
      linarith
    rw [sub_add_sub_comm,←add_smul,←add_smul,sub_add_cancel,one_smul,hs]
  exact h a ha _ (hr _ hi').2 _ (hr _ hk).2 hu (ht'.symm ▸ (hr _ hj).2)

theorem Free.small (h : Free A (ratios (2*K^3+1))) (hk : (A-A).card ≤ K*A.card) :
    A.card ≤ LineBound.threshold 2 K := by
  by_contra! hn
  have ha := card_pos.mp ((Nat.zero_le _).trans_lt hn)
  obtain ⟨d,hd,he⟩ := LineBound.box_collision (L:=2*K^3+1) ha hk hn
  have ht := (h.translate_bound hd he).trans (Nat.mul_le_mul_left _ (LineBound.iterated ha hk 2 1))
  rw [← mul_assoc] at ht
  exact Nat.not_succ_le_self _ (Nat.le_of_mul_le_mul_right ht (card_pos.mpr ha))

def tests (C : ℕ) := ratios (2*doubling C^3+1)

/-- Avoiding a fixed finite list of rational collinear ratios suffices for
a prescribed upper bound on the normalized additive energy. -/
theorem Free.sparse (h : Free P (tests C)) (hn : LineBound.limit 2 C < P.card) :
    C*additive P < P.card^3 := by
  by_contra! he
  obtain ⟨Y,hy,hc,hd⟩ := Progressions.extract (Nat.zero_le _ |>.trans_lt hn) he
  exact hn.not_ge (hc.trans (Nat.mul_le_mul_left _ ((h.mono hy).small hd)))

end Directions.BandGap.Lift.Rich
