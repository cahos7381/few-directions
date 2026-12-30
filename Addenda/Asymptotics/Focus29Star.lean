module

public import Addenda.Asymptotics.Focus29Pivot

/-!
# A large star with widely separated ranks

Take the right endpoint of many marked edges as observer. Only a fixed
fraction is lost when requiring every two remaining ranks to differ by
more than a prescribed constant.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Focus

open scoped Classical

open Burst

variable {P : Finset ℂ} {E F : Finset (ℂ × ℂ)} {e f : ℂ × ℂ} {x y z : ℂ}
    {μ d : ℝ} {s : (ℂ × ℂ) → ℝ} {v : ℕ → ℝ} {B C D H A L R T k q n M K i j b : ℕ}

def Apart (P : Finset ℂ) (R : ℕ) (e f : ℂ × ℂ) :=
  label P e+R < label P f ∨ label P f+R < label P e

def Nearby (P : Finset ℂ) (R : ℕ) (e f : ℂ × ℂ) : Prop :=
  ¬Apart P R e f

theorem unique_label (hp : Wiring.Regular P) (he : Long P B e) (hf : Long P B f)
    (hx : e.2 = f.2) (hh : label P e = label P f) : e = f := by
  have ha : Wiring.Edge P (label P f) e.2 e.1 :=
    Wiring.Edge.flip ⟨he.fst,he.snd,ne_of_apply_ne _ he.lt.ne,hh⟩
  rw [hx] at ha
  exact Prod.ext (hp.unique ha (Wiring.Edge.flip
    ⟨hf.fst,hf.snd,ne_of_apply_ne _ hf.lt.ne,rfl⟩)) hx

theorem star (R : ℕ) (hp : Wiring.Regular P) (hn : 0 < P.card)
    (hs : P.card^2 ≤ q*E.card) (he : ∀ e ∈ E, Long P B e) :
    ∃ x : ℂ, ∃ F ⊆ E, P.card ≤ q*(2*R+2)*F.card ∧
      (∀ e ∈ F, e.2 = x) ∧ ∀ e ∈ F, ∀ f ∈ F, e ≠ f → Apart P R e f := by
  let U (x : ℂ) := E.filter (fun e => e.2 = x)
  obtain ⟨x,_,hx⟩ := P.exists_max_image (fun x => (U x).card) (card_pos.mp hn)
  have hh : E.card ≤ (U x).card*P.card := by
    have hi : E.image Prod.snd ⊆ P := image_subset_iff.mpr fun e h => (he e h).snd
    exact (card_le_mul_card_image E _ (fun y h => hx y (hi h))).trans
      (Nat.mul_le_mul_left _ (card_le_card hi))
  have hu : P.card ≤ q*(U x).card := by
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [mul_assoc,← pow_two]
    exact hs.trans (Nat.mul_le_mul_left _ hh)
  have hU : U x ⊆ E := filter_subset ..
  have hc (e) (h : e ∈ U x) : e.2 = x := (mem_filter.mp h).2
  let Z := Nearby P R
  have hz (e f : ℂ × ℂ) : Z e f → Z f e := by unfold Z Nearby Apart; tauto
  have hd (e) (_ : e ∈ U x) : ((U x).filter (Z e)).card ≤ 2*R+1 := by
    let I := Icc (label P e-R) (label P e+R)
    have hi : ((U x).filter (Z e)).card ≤ I.card := by
      apply card_le_card_of_injOn (label P)
      · intro a ha
        have ht := (mem_filter.mp ha).2
        unfold Z Nearby Apart at ht
        exact mem_Icc.mpr ⟨by omega,by omega⟩
      intro a ha b hb ht
      have ha' := (mem_filter.mp ha).1
      have hb' := (mem_filter.mp hb).1
      exact unique_label hp (he _ (hU ha')) (he _ (hU hb')) ((hc a ha').trans (hc b hb').symm) ht
    apply hi.trans
    unfold I
    rw [Nat.card_Icc]
    omega
  obtain ⟨F,hf,hf',hF⟩ := separate (V:=U x) (W:=2*R+1) Z hz hd
  refine ⟨x,F,hf.trans hU,?_,fun e h => hc e (hf h),
    fun _ h₁ _ h₂ h₃ => of_not_not (hF _ h₁ _ h₂ h₃)⟩
  rw [mul_assoc]
  exact hu.trans (Nat.mul_le_mul_left _ hf')

def reach (q D R : ℕ) := 2*D*(q*(2*R+2))

theorem star_sample (R : ℕ) (hp : Wiring.Regular P) (hD : 0 < D) (hq : 0 < q)
    (hn : 0 < P.card) (hl : q*(2*R+2)*(2*n) ≤ P.card)
    (hm : (lines P).card ≤ D*P.card) (hs : P.card^2 ≤ q*E.card) (he : ∀ e ∈ E, Long P B e) :
    ∃ x : ℂ, ∃ F ⊆ E, (∀ e ∈ F, e.2 = x) ∧
      (∀ e ∈ F, ∀ f ∈ F, e ≠ f → Apart P R e f) ∧
      ∃ a ∈ F, ∃ f : ℕ → ℂ × ℂ, Set.InjOn f ↑(range n) ∧
        ∀ i, f i ∈ F ∧ |shift P (angle a) (f i)| ≤ reach q D R*(i+1:ℝ) := by
  obtain ⟨x,F,hF,hf,hx,ha⟩ := star R hp hn hs he
  have hF' : F.Nonempty := card_pos.mp (Nat.pos_of_ne_zero (by
    intro h
    rw [h,mul_zero] at hf
    exact hn.not_ge hf))
  have hv : 2*n ≤ F.card := Nat.le_of_mul_le_mul_left (hl.trans hf) (by positivity)
  refine ⟨x,F,hF,hx,ha,?_⟩
  have hR : (0:ℝ) < reach q D R := by unfold reach; positivity
  apply select_near (S:=F) (u:=fun e => (label P e:ℝ)) hv hF' hR
  intro a hat b _
  have hc : (slopeSet P).card ≤ D*P.card := by
    rw [card_lines] at hm
    exact card_image_le.trans hm
  have hd : label P a ≤ D*(q*(2*R+2)*F.card) :=
    ((rank_lt (he a (hF hat)).direction).le.trans hc).trans (Nat.mul_le_mul_left _ hf)
  have h₁ : 2*(label P a:ℝ) ≤ reach q D R*(F.card:ℝ) := by
    exact_mod_cast (show 2*label P a ≤ reach q D R*F.card by
      unfold reach
      linarith only [hd])
  linarith only [h₁,Nat.cast_nonneg (α:=ℝ) (label P b)]

end Directions.BandGap.Escape28.Clock.Focus
