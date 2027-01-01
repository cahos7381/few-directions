/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.DuoSides
public import Power31.Two.TwoInverse

/-!
# Uniform three-ray dictionary for all two-speed patterns
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

open Bands _root_.Directions.BandGap.Lift.Duo

variable {P : Flow Ω} {ω : Ω} {N R J T H q C : ℕ} {Q D : ℤ → ℂ} {G : Set ℂ}
  {x y u v : ℤ} {X Y I : Finset ℤ} {E : Finset (ℤ × ℤ)} {A : Finset ℝ}


open Shelves

namespace Bands
variable {v : ℤ → ℝ} {f : ℤ → ℤ → ℤ}

theorem uniform_faults (hb : BetweenRows v f) (hs : ∀ i j, f i j = f j i)
    (A : Finset ℝ) (R C L q : ℕ) :
    ∀ T : ℕ, 7*q*(A ×ˢ A).card*Bands.cost R*(2*C+1)+1 ≤ T → L ≤ T →
      q*(faultsIn v f A (C*T) R (T+L) (7*q*(A ×ˢ A).card*Bands.cost R*(2*C+1)+1)).card < T^2 := by
  let c := (A ×ˢ A).card
  let M := 7*q*c*Bands.cost R*(2*C+1)+1
  have hm : 0 < M := Nat.succ_pos _
  intro T hT hL
  have ht := hm.trans_le hT
  let n := 2*((T+L)/M+1)+1
  have hh : (faultsIn v f A (C*T) R (T+L) M).card ≤ c*(n*(Bands.cost R*(2*(C*T)+1))) :=
    card_biUnion_le_card_mul _ _ _ (fun _ _ => faults_bound hm hb hs ..)
  have ha : 2*(C*T)+1 ≤ (2*C+1)*T := by simpa only [Tail.size_axis] using axis_lin C ht
  have hn : M*n ≤ 7*T := bins hT (by omega)
  apply Nat.lt_of_mul_lt_mul_left (a:=M)
  calc
    _ ≤ M*(q*(c*(n*(Bands.cost R*((2*C+1)*T))))) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      exact hh.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha)))
    _ = (M*n)*(q*c*Bands.cost R*(2*C+1)*T) := by ring
    _ ≤ (7*T)*(q*c*Bands.cost R*(2*C+1)*T) := Nat.mul_le_mul_right _ hn
    _ = 7*q*c*Bands.cost R*(2*C+1)*T^2 := by ring
    _ < M*T^2 := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)

end Bands

theorem uniform_glitches (hd : P.Travelling ω) (hs : P.Single ω) (he : P.Separated ω)
    (ha : ∀ i, P.speed ω i ∈ A) (hc : A.card=2) (q : ℕ) (hr : R=2*q*3*2*7*3+1)
    (hh : H=7*(2*q)*4*Bands.cost R*3+1) (n : ℕ) (hr' : R ≤ n) (hh' : H ≤ n) :
    ∀ N ≤ n, q*(P.glitches ω N n R H).card < n^2 := by
  have hm : 7*(2*q)*(A ×ˢ A).card*Bands.cost R*(2*1+1)+1 = H := by
    rw [card_product,hc,hh]
  have hn := uniform_faults (hd.between_rows hs he) hs.agree A R 1 0 (2*q) n
    (hm.le.trans hh') (Nat.zero_le _)
  simp only [one_mul,Nat.add_zero,hm] at hn
  have hr : 2*q*3*A.card*7*3 < R := by rw [hc,hr];omega
  intro N hN
  have hr₀ : 0 < R := Nat.zero_lt_of_lt hr
  have hn₀ := hr₀.trans_le hr'
  let L := P.lonely ω A N R 3
  let F := faultsIn (P.speed ω) (P.contact ω) A n R n H
  have hb : P.glitches ω N n R H ⊆ (L ×ˢ Tail.axis N) ∪ F := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hxy,hb⟩ := mem_filter.mp hp
    obtain ⟨hm,hv,ht⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    by_cases hc : 3 ≤ (P.satellites ω N R x).card
    · have hi : Tail.axis N ⊆ Tail.axis n := Icc_subset_Icc (by omega) (by omega)
      exact mem_union_right _ (faultsIn_mem (hi hx) (hi hy) (ha x) (ha y)
        hv ht fun hh => hb ⟨hc,hh⟩)
    exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hx,ha _,lt_of_not_ge hc⟩,hy⟩)
  have hl : 2*q*(L.card*(Tail.axis N).card) < n^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=R)
    have hu : R*(Tail.axis (N/R+1)).card ≤ 7*n := by
      rw [Tail.size_axis]
      exact bins hr' (by omega)
    have ht : (Tail.axis N).card ≤ 3*n := by rw [Tail.size_axis];omega
    calc
      _ ≤ R*(2*q*((3*(A.card*(Tail.axis (N/R+1)).card))*(3*n))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
            (lonely_count hr₀ N 3) ht))
      _ = 2*q*3*A.card*(R*(Tail.axis (N/R+1)).card)*(3*n) := by ring
      _ ≤ 2*q*3*A.card*(7*n)*(3*n) := by gcongr
      _ = 2*q*3*A.card*7*3*n^2 := by ring
      _ < R*n^2 := Nat.mul_lt_mul_of_pos_right hr (by positivity)
  have hc := Nat.mul_le_mul_left (2*q) ((card_le_card hb).trans (card_union_le _ _))
  rw [card_product,mul_add,mul_assoc 2 q,mul_assoc 2 q,mul_assoc 2 q] at hc
  change 2*q*F.card < n^2 at hn
  rw [mul_assoc 2 q] at hn hl
  omega

theorem uniform_screen (q : ℕ) :
    ∃ R H : ℕ, ∀ᶠ n : ℕ in atTop, ∀ {ω : Ω}, P.Travelling ω → P.Single ω →
      P.Separated ω → ¬P.Three ω → q*(P.glitches ω n n R H).card < n^2 := by
  let R := 2*q*3*2*7*3+1
  let H := 7*(2*q)*4*Bands.cost R*3+1
  refine ⟨R,H,?_⟩
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop H] with n hr hh
  intro ω hd hs he ht
  obtain ⟨a,b,hne,ha⟩ := two_values ht
  have hv : ∀ i, P.speed ω i ∈ ({a,b} : Finset ℝ) := by simpa using ha
  exact uniform_glitches hd hs he hv (by simp [hne]) q rfl rfl n hr hh n le_rfl

theorem RayPlot.screened {F : Finset (ℂ × ℂ)}
    (hd : P.Travelling ω) (he : P.Separated ω) (hp : P.RayPlot ω J N Q D G)
    (hN : 0 < N) (hg : q*(P.glitches ω N N R H).card < N^2)
    (hf : F ⊆ (P.exchanges ω N N).image (paired Q)) :
    ∃ U ⊆ F, q*(F.card-U.card) < N^2 ∧ Dictionary U (3*(2*H+1)^2) N := by
  let A := P.exchanges ω N N
  let B := P.glitches ω N N R H
  let W := (A \ B).image (paired Q)
  let U := F ∩ W
  have hs : A \ B ⊆ P.exchanges ω N N := sdiff_subset
  have hb : ∀ p ∈ A \ B, P.Screen ω N R H p.1 p.2 := by
    intro p hp
    exact of_not_not fun h => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hs hp,h⟩)
  obtain ⟨u,v,hr⟩ := P.rows ω N R
  refine ⟨U,inter_subset_left,?_,Dictionary.restrict
    ⟨_,_,hp.record he hs hr hb,hp.words he hd hN hs hr hb⟩ inter_subset_right⟩
  have hu : F ⊆ U ∪ B.image (paired Q) := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (hf ha)
    by_cases hh : p ∈ B
    · exact mem_union_right _ (mem_image_of_mem _ hh)
    exact mem_union_left _ (mem_inter.mpr ⟨ha,mem_image_of_mem _ (mem_sdiff.mpr ⟨hp,hh⟩)⟩)
  have hc := ((card_le_card hu).trans (card_union_le ..)).trans
    (Nat.add_le_add_left (card_image_le (s:=B) (f:=paired Q)) U.card)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left q (show F.card-U.card ≤ B.card by omega)) hg

end Flow

end Directions.BandGap.Lift.Rank.Wild
