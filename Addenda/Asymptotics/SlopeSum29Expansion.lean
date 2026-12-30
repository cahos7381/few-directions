module

public import Addenda.Asymptotics.SlopeSum29Speed

/-!
# Writing an actual displacement as a short integral combination

Every descent step subtracts a number between half a unit and three
halves of a unit. Only the final small remainder may be charged as zero.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.SlopeSum

open scoped Classical Pointwise

open BandGap.Escape28.Clock BandGap.Escape28.Clock.Focus

variable {S T A B U V X Y F : Finset ℝ} {x y a b t u v g : ℝ}
    {L K M N n r q C H R i j : ℕ}


open Steps Burst

theorem enumerate (h : A.card ≤ r) : ∃ f : Fin r → ℝ, ∀ a ∈ A, ∃ i, f i = a :=
  ⟨fun i => dir A i.val,fun _ ha => ⟨⟨rank A _,(rank_lt ha).trans_le h⟩,dir_rank ha⟩⟩

theorem prepend {f : Fin r → ℝ} (i : Fin r) (hi : 1 ≤ f i)
    (h : Match f K x) : Match f K (f i+x) := by
  obtain ⟨z,hz,ha,hb⟩ := h
  let u : Fin r → ℤ := Pi.single i 1
  have hu : word f u = f i := by simp [word,u,Pi.single_apply]
  have hv : word f (u+z) = f i+word f z := by
    rw [←hu]
    simp only [word,Pi.add_apply,add_zsmul,sum_add_distrib]
  have hp : 0 ≤ f i := zero_le_one.trans hi
  refine ⟨u+z,?_⟩
  rw [hv,add_sub_add_left_eq_sub]
  refine ⟨add_nonneg hp hz,fun a => ?_,by linarith only [hb,hp]⟩
  rw [Pi.add_apply,Int.cast_add]
  apply (abs_add_le ..).trans
  apply add_le_add _ (ha a)
  by_cases he : a = i
  · simpa [he,u] using hi
  simpa [u,Pi.single_apply,he] using hp

def palette (Y F : Finset ℝ) (g : ℝ) :=
  core Y (2*g) ∪ F.image fun f => g+f

def slots (C H : ℕ) := H*(5*C)+C

theorem palette_size (h : Approx S Y F C n) (hs : Scale Y F H R g) :
    (palette Y F g).card ≤ slots C H := by
  apply (card_union_le ..).trans
  apply Nat.add_le_add _ (card_image_le.trans h.fixed)
  simpa only [Nat.cast_ofNat,show 2*2+1=5 by decide] using h.bins hs.pos hs.count 2

def Ready (Y : Finset ℝ) (g : ℝ) (p K : ℕ) :=
  ∀ t ∈ core Y g, 0 ≤ t → 1 ≤ (p:ℝ)/g*t ∨ (K:ℝ)*((p:ℝ)/g*t) ≤ 1

theorem expansion (h : Approx S Y F C n) (hs : Scale Y F H R g)
    {p : ℕ} (hp : 2 ≤ p) (hk : Ready Y g p K)
    {f : Fin r → ℝ} (hf : ∀ a ∈ palette Y F g, ∃ i, f i = (p:ℝ)/g*a)
    (ht : t ∈ Y) (ht' : 0 ≤ t) (hu : t ≤ (R:ℝ)*g) :
    Match f K ((p:ℝ)/g*t) := by
  have hg := hs.pos
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hm (x : ℝ) (hx : g ≤ 2*x) : 1 ≤ (p:ℝ)/g*x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hg,one_mul]
    exact hx.trans (mul_le_mul_of_nonneg_right hp' (by linarith only [hg,hx]))
  let X := Y.filter fun y => 0 ≤ y ∧ y ≤ (R:ℝ)*g ∧ ¬Match f K ((p:ℝ)/g*y)
  by_contra hn
  obtain ⟨y,hy,hmin⟩ := X.exists_min_image id ⟨t,mem_filter.mpr ⟨ht,ht',hu,hn⟩⟩
  obtain ⟨hy,ha,hb,hc⟩ := mem_filter.mp hy
  apply hc
  by_cases hl : y ≤ 2*g
  · obtain ⟨i,hi⟩ := hf y (mem_union_left _ (mem_filter.mpr ⟨hy,by rwa [abs_of_nonneg ha]⟩))
    by_cases he : 1 ≤ (p:ℝ)/g*y
    · apply match_one i (by rwa [hi])
      simp [hi]
    have hh : y < g := lt_of_not_ge fun h' => he (hm y (by linarith only [hg,h']))
    have hh' := (hk _ (mem_filter.mpr ⟨hy,by rw [abs_of_nonneg ha]; exact hh.le⟩) ha).resolve_left he
    exact match_zero (by rwa [abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)/g*y)])
  obtain ⟨b,hb',hv,hw⟩ := h.correct _ (sub_mem_sub hy hs.mem)
  have hs' := hs.small b hb' (hv.trans (by
    rw [abs_of_pos (by linarith : 0 < y-g)]
    linarith only [hg,hb]))
  have h₁ := (abs_le.mp (show |b| ≤ g/2 by linarith only [hs']))
  obtain ⟨i,hi⟩ := hf _ (mem_union_right _ (mem_image_of_mem (fun a => g+a) hb'))
  have hh : Match f K ((p:ℝ)/g*(y-g-b)) := by
    by_contra hx
    have hx' : y-g-b ∈ X := mem_filter.mpr ⟨hw,by linarith,by linarith,hx⟩
    have : y ≤ y-g-b := hmin _ hx'
    linarith
  have hd := prepend i (by rw [hi]; exact hm _ (by linarith)) hh
  rwa [hi,← mul_add,show g+b+(y-g-b) = y by ring] at hd

end Directions.SlopeSum
