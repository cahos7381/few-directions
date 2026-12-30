module

public import Addenda.Asymptotics.SlopeSum29Walk

/-!
# Both centered speed estimates

A small total rank budget for S+Y controls every window around most
centers. The count of elements in a short interval gives the reverse
inequality, with constants independent of the reach.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.SlopeSum

open scoped Classical Pointwise

open BandGap.Escape28.Clock BandGap.Escape28.Clock.Focus

variable {S T A B U V X Y F : Finset ℝ} {x y a b t u v g : ℝ}
    {L K M N n r q C H R i j : ℕ}


open Burst

theorem rank_charge (h : Approx S Y F C n) (_hx : x ∈ S) (hy : y ∈ S)
    (ht : |x-y| ≤ t) :
    rank S x ≤ rank S y+(core Y t).card := by
  let A := S.filter (· < x)
  let B := S.filter (· < y)
  have hv : (A \ B).card ≤ (core Y t).card := by
    apply card_le_card_of_injOn (fun z => z-y)
    · intro z hz
      obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      have hh : y ≤ z := le_of_not_gt fun he => hn (mem_filter.mpr ⟨hz,he⟩)
      refine mem_filter.mpr ⟨h.diff _ hz _ hy,?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hh)]
      linarith only [hz',(abs_le.mp ht).2]
    exact fun _ _ _ _ hh => sub_left_inj.mp hh
  have hi := card_le_card (show A ⊆ B ∪ (A \ B) from fun z hz => by
    by_cases he : z ∈ B
    · exact mem_union_left _ he
    exact mem_union_right _ (mem_sdiff.mpr ⟨hz,he⟩))
  exact (hi.trans (card_union_le ..)).trans (Nat.add_le_add_left hv _)

theorem Scale.density (h : Approx S Y F C n) (hs : Scale Y F H R g)
    (hx : x ∈ S) {p : ℕ} (hp : 0 < p) :
    Density S (2*H*C) ((p:ℝ)/g) x := by
  intro r y hy ht
  have hg := hs.pos
  rw [abs_mul,abs_of_pos (by positivity : 0 < (p:ℝ)/g),div_mul_eq_mul_div,
    div_le_iff₀ hg] at ht
  have hh : |y-x| ≤ r*g :=
    (le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.mpr hp)).trans ht
  have hw : (core Y ((r:ℝ)*g)).card ≤ 2*H*C*(r+1) := by
    apply (h.bins hg hs.count r).trans
    linarith only [Nat.zero_le (H*C)]
  exact ⟨(rank_charge h hy hx hh).trans (Nat.add_le_add_left hw _),
    (rank_charge h hx hy (by rwa [abs_sub_comm])).trans (Nat.add_le_add_left hw _)⟩

def strained (S U : Finset ℝ) (L : ℕ) :=
  exceptional (fun i => (rank U (dir S i):ℝ)) L 0 (S.card-1)

theorem few_strained (U S : Finset ℝ) (L : ℕ) :
    L*(strained S U L).card ≤ 2*U.card := by
  by_cases h : 0 < S.card
  · have hb : S.card-1 < S.card := by omega
    have ht := maximal (f:=fun i => (rank U (dir S i):ℝ)) (Nat.zero_le (S.card-1))
      (fun i j _ hij hj => Nat.cast_le.mpr (rank_mono _ (dir_mono hij (hj.trans_lt hb)))) L
    have hh : rank U (dir S (S.card-1)) ≤ U.card := card_filter_le _ _
    have hw : (L:ℝ)*(strained S U L).card ≤ 2*(U.card:ℝ) := by
      unfold strained
      linarith only [ht, Nat.cast_le (α:=ℝ) |>.mpr hh,
        Nat.cast_nonneg (α:=ℝ) (rank U (dir S 0))]
    exact_mod_cast hw
  have hh : S.card-1 = 0 := by omega
  simp [strained,exceptional,hh,filter_singleton,FastLeft,FastRight]

theorem slow (hx : x ∈ S) (h : rank S x ∉ strained S U L) : Slow S U L x := by
  have ha := rank_lt hx
  have hi : rank S x ∈ Icc 0 (S.card-1) := mem_Icc.mpr ⟨by omega,by omega⟩
  intro i y hy h₁ h₂
  have hb := rank_lt hy
  constructor
  · by_contra! he
    have hl : rank S y < rank S x := by
      by_contra! hh
      have := rank_mono U (ordered hx hy hh)
      omega
    apply h (mem_union_left _ (mem_filter.mpr ⟨hi,rank S y,Nat.zero_le _,hl,?_⟩))
    simp only [dir_rank hx,dir_rank hy]
    have hh := Nat.mul_le_mul_left L h₁
    rw [mul_add] at hh
    have ht : L*rank S x+rank U y < rank U x+L*rank S y := by omega
    have hv := Nat.cast_lt (α:=ℝ) |>.mpr ht
    push_cast at hv
    linarith only [hv]
  by_contra! he
  have hr : rank S x < rank S y := by
    by_contra! hh
    have := rank_mono U (ordered hy hx hh)
    omega
  apply h (mem_union_right _ (mem_filter.mpr ⟨hi,rank S y,hr,by omega,?_⟩))
  simp only [dir_rank hx,dir_rank hy]
  have hh := Nat.mul_le_mul_left L h₂
  rw [mul_add] at hh
  have ht : L*rank S y+rank U x < rank U y+L*rank S x := by omega
  have hv := Nat.cast_lt (α:=ℝ) |>.mpr ht
  push_cast at hv
  linarith only [hv]

end Directions.SlopeSum
