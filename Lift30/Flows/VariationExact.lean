/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.VariationLimit

/-!
# Exact eventual equality of all calibrated labels
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Exact

open Topology
open _root_.Lift30 (MarkedFrame secTime ClockRigidity)
variable {α I J : Type*} {l : Filter α}
  {v u : I → ℝ} {t : J → ℝ} {E : I → I → J → Prop}
  {V A B : I → α → ℝ} {d : J → α → ℝ}
  {W : Set J} {P : Set I} {a b i j p q : I} {k m : J}

variable {M : ℝ} {r s z : J} {U : I → α → ℝ} {T : J → α → ℝ}

/-- Each incidence becomes exact in the approximating drawings at its own
stage. There is no common stage for infinitely many incidences. -/
structure Drawing (l : Filter α) (v u : I → ℝ) (t : J → ℝ) (E : I → I → J → Prop)
    (V U : I → α → ℝ) (T : J → α → ℝ) : Prop where
  inj : Function.Injective v
  eq : ∀ i j k, E i j k → u i-u j = t k*(v i-v j)
  tendV : ∀ i, Tendsto (V i) l (𝓝 (v i))
  tendU : ∀ i, Tendsto (U i) l (𝓝 (u i))
  tendT : ∀ j, Tendsto (T j) l (𝓝 (t j))
  realize : ∀ i j k, E i j k → ∀ᶠ n in l,
    U i n-U j n = T k n*(V i n-V j n)

def deviation {β : Type*} (X : β → α → ℝ) (x : β → ℝ) (e : α → ℝ) (i : β) (n : α) :=
  (X i n-x i)/e n

theorem Drawing.errors (h : Drawing l v u t E V U T) {f : Filter α} (hf : f ≤ l) (e : α → ℝ) :
    ErrorSystem f v u t E V (deviation V v e) (deviation U u e) (deviation T t e) := by
  refine ⟨h.inj,h.eq,fun i => (h.tendV i).mono_left hf,?_⟩
  intro i j k he
  filter_upwards [(h.realize _ _ _ he).filter_mono hf] with n hn
  unfold deviation
  rw [← sub_div,← sub_div,← mul_div_assoc,← sub_div,← mul_div_assoc]
  apply congrArg (fun z => z / e n)
  linear_combination hn - h.eq i j k he

theorem dominant {f : J → α → ℝ} {j : J} (S : Set J) (hs : S.Finite)
    (h : ∃ᶠ n in l, f j n ≠ 0) :
    ∃ (i : J) (F : Ultrafilter α), (F : Filter α) ≤ l ∧
      ∀ᶠ n in (F : Filter α), f i n ≠ 0 ∧ ∀ k ∈ S, |f k n| ≤ |f i n| := by
  let A := (hs.insert j).toFinset
  have hj : j ∈ A := (Set.Finite.mem_toFinset _).mpr (Set.mem_insert ..)
  have he : ∃ᶠ n in l, ∃ i : A, f i n ≠ 0 ∧ ∀ k ∈ S, |f k n| ≤ |f i n| := by
    apply h.mono
    intro n hn
    obtain ⟨i,hi,hm⟩ := exists_max_image A (fun k => |f k n|) ⟨j,hj⟩
    exact ⟨⟨i,hi⟩,abs_pos.mp ((abs_pos.mpr hn).trans_le (hm _ hj)),fun k hk =>
      hm k ((Set.Finite.mem_toFinset _).mpr (Set.mem_insert_of_mem j hk))⟩
  obtain ⟨i,hi⟩ := frequently_exists.mp he
  have hn := frequently_iff_neBot.mp hi
  obtain ⟨F,hF⟩ := @Ultrafilter.exists_le _ _ hn
  exact ⟨i,F,hF.trans inf_le_left,le_principal_iff.mp (hF.trans inf_le_right)⟩

theorem Drawing.exact_label (h : Drawing l v u t E V U T)
    (hf : FrameSystem v u t E W M) (hpq : p ≠ q) (hc : ClockRigidity v t E)
    (ht : Triple t r s z) (hr : ∀ᶠ n in l, T r n = t r)
    (hs : ∀ᶠ n in l, T s n = t s) (hz : ∀ᶠ n in l, T z n = t z) (j : J) :
    ∀ᶠ n in l, T j n = t j := by
  by_contra! hne
  let f (k : J) (n : α) := T k n - t k
  have hj : ∃ᶠ n in l, f j n ≠ 0 := hne.mono fun _ hn => sub_ne_zero.mpr hn
  obtain ⟨i,F,hF,hi⟩ := dominant _ (hf.finite M) hj
  have hd (k) (hk : k ∈ Seeds t W M) :
      Settles (F : Filter α) (deviation T t (f i) k) := by
    apply bounded_settles
    filter_upwards [hi] with n hn
    change |f k n / f i n| ≤ 1
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr hn.1)).mpr (hn.2 _ hk)
  have h0 (k : J) (hk : ∀ᶠ n in l, T k n = t k) :
      ∀ᶠ n in (F : Filter α), deviation T t (f i) k n = 0 := by
    filter_upwards [hk.filter_mono hF] with n hn
    simp [deviation,hn]
  have hlim := (h.errors hF (f i)).rigid hf hd hpq hc ht (h0 _ hr) (h0 _ hs) (h0 _ hz) i
  have he : ∀ᶠ n in (F : Filter α), deviation T t (f i) i n = 1 :=
    hi.mono fun n hn => div_self hn.1
  exact zero_ne_one (tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds he)

end Directions.BandGap.Lift.Exact
