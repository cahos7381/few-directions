module

public import Addenda.Asymptotics.SlopeSum29Approx

/-!
# Uniform counting in intervals of a chosen length

The color from the cover suffices to control the count in every interval.
Within a color and a single short interval one may subtract any chosen
element without leaving the symmetric set.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.SlopeSum

open scoped Classical Pointwise

open BandGap.Escape28.Clock BandGap.Escape28.Clock.Focus

variable {S T A B U V X Y F : Finset ℝ} {x y a b t u v g : ℝ}
    {L K M N n r q C H R i j : ℕ}


def core (Y : Finset ℝ) (g : ℝ) := Y.filter fun y => |y| ≤ g

theorem Approx.bins (h : Approx S Y F C n) (hg : 0 < g)
    (hc : (core Y g).card ≤ H) (r : ℕ) :
    (core Y ((r:ℝ)*g)).card ≤ H*((2*r+1)*C) := by
  obtain ⟨c,ht,he⟩ := h.localize
  let V := core Y ((r:ℝ)*g)
  let f (x : ℝ) := ⌊(x+(r:ℝ)*g)/g⌋₊
  let p (x : ℝ) := (f x,c x)
  have hs (x) (hx : x ∈ V) : (f x:ℝ)*g ≤ x+r*g ∧ x+r*g < ((f x:ℝ)+1)*g := by
    have hh := (abs_le.mp (mem_filter.mp hx).2).1
    exact ⟨(le_div_iff₀ hg).mp (Nat.floor_le (div_nonneg (by linarith) hg.le)),
      (div_lt_iff₀ hg).mp (Nat.lt_floor_add_one _)⟩
  have hi : V.image p ⊆ range (2*r+1) ×ˢ Y.image c := by
    apply image_subset_iff.mpr
    intro x hx
    obtain ⟨hx',ht'⟩ := mem_filter.mp hx
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),mem_image_of_mem c hx'⟩
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply le_of_mul_le_mul_right _ hg
    change (f x:ℝ)*g ≤ ↑(2*r)*g
    push_cast
    linarith only [(hs x hx).1,(abs_le.mp ht').2]
  have hu : (V.image p).card ≤ (2*r+1)*C := by
    apply (card_le_card hi).trans
    rw [card_product,card_range]
    exact Nat.mul_le_mul_left _ ht
  refine le_trans ?_ (Nat.mul_le_mul_left H hu)
  apply card_le_mul_card_image V
  intro w hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  apply le_trans _ hc
  apply card_le_card_of_injOn (fun y => y-x)
  · intro y hy
    obtain ⟨hy,hp⟩ := mem_filter.mp hy
    have hf : f y = f x := congrArg Prod.fst hp
    have hh := hs y hy
    rw [hf] at hh
    refine mem_filter.mpr ⟨he _ (mem_filter.mp hy).1 _ (mem_filter.mp hx).1
      (congrArg Prod.snd hp),abs_le.mpr ?_⟩
    constructor <;> linarith only [(hs x hx).1,(hs x hx).2,hh.1,hh.2]
  exact fun _ _ _ _ hh => sub_left_inj.mp hh

theorem larger (hf : ∀ y ∈ Y, -y ∈ Y) (hu : (core Y g).card < Y.card) :
    ∃ x ∈ Y, g < x ∧ (core Y x).card ≤ (core Y g).card+2 := by
  have hu' : (Y.filter (g < ·)).Nonempty := by
    obtain ⟨a,ha,hb⟩ := exists_mem_notMem_of_card_lt_card hu
    have hv : g < |a| := lt_of_not_ge fun h => hb (mem_filter.mpr ⟨ha,h⟩)
    rcases le_total 0 a with hh|hh
    · exact ⟨a,mem_filter.mpr ⟨ha,by rwa [abs_of_nonneg hh] at hv⟩⟩
    exact ⟨-a,mem_filter.mpr ⟨hf a ha,by rwa [abs_of_nonpos hh] at hv⟩⟩
  obtain ⟨x,hx,hm⟩ := (Y.filter (g < ·)).exists_min_image id hu'
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  have hs : core Y x ⊆ insert x (insert (-x) (core Y g)) := by
    intro y hy
    obtain ⟨hy,hh⟩ := mem_filter.mp hy
    by_cases h : |y| ≤ g
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hy,h⟩))
    have he : |y| ∈ Y := by
      rcases le_total 0 y with ht|ht
      · rwa [abs_of_nonneg ht]
      rw [abs_of_nonpos ht]
      exact hf _ hy
    have he' := hh.antisymm (hm _ (mem_filter.mpr ⟨he,lt_of_not_ge h⟩))
    rcases le_total 0 y with ht|ht
    · rw [abs_of_nonneg ht] at he'
      exact mem_insert.mpr (Or.inl he')
    rw [abs_of_nonpos ht] at he'
    exact mem_insert_of_mem (mem_insert.mpr (Or.inl (by linarith only [he'])))
  exact ⟨x,hx,hx',(card_le_card hs).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_insert_le _ _) 1))⟩

theorem start (h : Approx S Y F C n) (hn : C < n) :
    ∃ g ∈ Y, 0 < g ∧ (core Y g).card ≤ 3 := by
  have hi : (core Y 0).card ≤ 1 := by
    have he : core Y 0 ⊆ {0} := by
      intro x hx
      exact mem_singleton.mpr (abs_nonpos_iff.mp (mem_filter.mp hx).2)
    simpa using card_le_card he
  have hu : (core Y 0).card < Y.card := by
    by_contra! hf
    have := h.size.trans (Nat.mul_le_mul_left C (hf.trans hi))
    omega
  obtain ⟨g,hg,hh,ht⟩ := larger h.flip hu
  exact ⟨g,hg,hh,by omega⟩

end Directions.SlopeSum
