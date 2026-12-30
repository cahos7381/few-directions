module

public import Addenda.Asymptotics.BadChart

/-!
# Moving between marks in normalized coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Tangencies

open Atoms Frequency
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a b c : Mark} {W : ℂ → ℕ}

def cuts (X Y : Finset ℂ) (r v : ℂ) (k : ℕ) :=
  ∀ S ⊆ marks X, 0 < S.card → S.card < (marks X).card →
    ∃ i ∈ S ×ˢ Y, ∃ j ∈ (marks X ×ˢ Y) \ (S ×ˢ Y), (freq r v j / freq r v i)^k = 1

namespace Frame

variable {F : Frame}

def site (F : Frame) (r : ℂ) (a : Mark) := mon r a * F.gauge a.2

theorem site_ne (hh : 0 < h) (hx : X ⊆ roots h) (hr : r ∈ roots h) (ha : a ∈ marks X) :
    F.site r a ≠ 0 := mul_ne_zero (unit_ne (roots_unit hh (mon_mem hh hx hr ha))) (F.unit _)

theorem link_step (g : Ref h K p Y v) (hf : F.charts Y v) (hx' : X ⊆ roots h) (hr : r ∈ roots h)
    (hc : cuts X Y r v k) (hs : S ⊆ marks X) (hn : 0 < S.card) (ht : S.card < (marks X).card) :
    ∃ i ∈ S, ∃ j ∈ marks X \ S, (F.site r j/F.site r i)^k ∈ F.cube 1 k := by
  obtain ⟨⟨i,x⟩,hi,⟨j,y⟩,hj,hv⟩ := hc S hs hn ht
  obtain ⟨hi,hx⟩ := mem_product.mp hi
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  obtain ⟨hj,hy⟩ := mem_product.mp hj
  refine ⟨i,hi,j,mem_sdiff.mpr ⟨hj,fun h => hj' (mem_product.mpr ⟨h,hy⟩)⟩,?_⟩
  have h₁ : (x,i.2) ∈ marks Y := mem_marks.mpr hx
  have h₂ : (y,j.2) ∈ marks Y := mem_marks.mpr hy
  have h₃ := unit_ne (roots_unit g.pos (factor_mem g.pos g.sub g.base h₁))
  have h₄ := unit_ne (roots_unit g.pos (factor_mem g.pos g.sub g.base h₂))
  have h₅ := unit_ne (roots_unit g.pos (mon_mem g.pos hx' hr (hs hi)))
  have h₆ := F.unit i.2
  have h₇ := F.unit j.2
  have he := F.div (hf x hx i.2) (hf y hy j.2) k
  rw [←one_mul ((_)^k),←hv,←mul_pow] at he
  convert he using 2
  dsimp [freq,site]
  field_simp

end Frame


namespace Frame

variable {F : Frame}

def close (F : Frame) (X : Finset ℂ) (r : ℂ) (k : ℕ) (a : Mark) (n : ℕ) :=
  (marks X).filter fun b => (F.site r b / F.site r a)^k ∈ F.cube n k

theorem adjacent (g : Ref h K p Y v) (hf : F.charts Y v) (hx : X ⊆ roots h) (hr : r ∈ roots h)
    (hc : cuts X Y r v k) (ha : a ∈ marks X) (n : ℕ) :
    min (n+1) (marks X).card ≤ (F.close X r k a n).card := by
  have nz (i) (hi : i ∈ marks X) := site_ne (F := F) g.pos hx hr hi
  induction n with
  | zero =>
    apply le_trans (min_le_left ..)
    exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,by rw [div_self (nz _ ha),one_pow];exact F.base ..⟩⟩
  | succ n ih =>
    have hm : F.close X r k a n ⊆ F.close X r k a (n+1) := by
      intro j hj
      obtain ⟨hj,hv⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj,by simpa using F.mul hv (F.base 1 k)⟩
    by_cases h₂ : (F.close X r k a n).card < (marks X).card
    · have hs : F.close X r k a n ⊆ marks X := filter_subset ..
      obtain ⟨j,hj,f,hf,he⟩ := link_step g hf hx hr hc hs (by omega) h₂
      obtain ⟨hf,hnf⟩ := mem_sdiff.mp hf
      have hd := F.mul (mem_filter.mp hj).2 he
      rw [←mul_pow,mul_comm,div_mul_div_cancel₀ (nz _ (hs hj))] at hd
      have hh := card_lt_card ((ssubset_iff_of_subset hm).mpr ⟨f,mem_filter.mpr ⟨hf,hd⟩,hnf⟩)
      omega
    exact le_trans (by omega) (card_le_card hm)

theorem between (g : Ref h K p Y v) (hf : F.charts Y v) (hx : X ⊆ roots h) (hr : r ∈ roots h)
    (hc : cuts X Y r v k) (ha : a ∈ marks X) (hb : b ∈ marks X) (hn : (marks X).card ≤ n+1) :
    (F.site r b / F.site r a)^k ∈ F.cube n k := by
  have hm := adjacent g hf hx hr hc ha n
  rw [min_eq_right hn] at hm
  have he : F.close X r k a n = marks X := eq_of_subset_of_card_le (filter_subset ..) hm
  exact (mem_filter.mp (he.symm ▸ hb : b ∈ F.close X r k a n)).2

end Frame

end Tangencies

end Trace

end Directions
