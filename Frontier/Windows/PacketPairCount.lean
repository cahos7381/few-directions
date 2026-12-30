/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketCount
public import Frontier.Windows.PacketPartition

/-!
# A paired alternative at almost every observed crossing
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

variable (P : Flow Ω)

def events (ω : Ω) (L N T : ℕ) :=
  (Tail.axis N ×ˢ Tail.axis N).filter fun w => P.observes ω L N T w.1 w.2

def paired (Q : ℤ → ℂ) (w : ℤ × ℤ) := (Q w.1,Q w.2)

def observedClass (ω : Ω) (Q : ℤ → ℂ) (L N T : ℕ) (a b : ℝ) :=
  ((P.events ω L N T).filter fun w => P.speed ω w.1 = a ∧ P.speed ω w.2 = b).image (paired Q)

def Matched (ω : Ω) (Q : ℤ → ℂ) (L N T H K C B : ℕ) (i j : ℤ) : Prop :=
  (P.LongLine ω Q N B i ∧ P.LongLine ω Q N B j) ∨
    Rich.Coupled (P.observedClass ω Q L N T (P.speed ω i) (P.speed ω j)) H K T C (Q i) (Q j)

def unpaired (ω : Ω) (Q : ℤ → ℂ) (L N T H K C B : ℕ) :=
  (P.events ω L N T).filter fun w => ¬P.Matched ω Q L N T H K C B w.1 w.2

variable {P} {ω : Ω} {N L T J : ℕ} {Q D : ℤ → ℂ} {G : Set ℂ}

theorem part_subset {bad : ℤ → Prop} {a : ℝ} :
    P.classPart ω Q N bad a ⊆ (Tail.axis N).image Q := image_mono _ (filter_subset ..)

theorem part_mem {bad : ℤ → Prop} {a : ℝ} {i : ℤ} (hi : i ∈ Tail.axis N)
    (he : P.speed ω i = a) (hb : bad i) : Q i ∈ P.classPart ω Q N bad a :=
  mem_image_of_mem _ (mem_filter.mpr ⟨hi,he,hb⟩)

theorem FiniteSpeeds.coupled (hp : P.FiniteSpeeds ω) (he : P.Separated ω)
    (L C q : ℕ) :
    ∃ H M : ℕ, 0 < M ∧ ∀ K : ℕ, ∀ᶠ T in atTop, ∀ {Q D : ℤ → ℂ} {G : Set ℂ} {B J : ℕ},
      P.RayPlot ω J ((C+1)*T) Q D G → M*B < T →
      q*(P.unpaired ω Q L ((C+1)*T) T H K M B).card < T^2 := by
  let V := C+1
  let r := 9*q
  obtain ⟨A,hA⟩ := hp (V*(4*r*V))
  let U := A ×ˢ A ×ˢ (univ : Finset Bool)
  obtain ⟨H,M,hm,hk⟩ := Rich.coupled_partition r (2*L+1) V U
  have hV : Tendsto (fun n : ℕ => V*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by unfold V; rw [add_mul,one_mul]; exact Nat.le_add_left ..)
      tendsto_id
  have h₃ : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 3*n;omega) tendsto_id
  refine ⟨H,M,hm,?_⟩
  intro K
  filter_upwards [hV.eventually hA,eventually_gt_atTop 0,h₃.eventually (hk K)]
    with T hZ hT h₀ Q D G B J hQ hB
  let N := V*T
  let Y := (Tail.axis N).image Q
  let Z := ((Tail.axis N).filter fun i => P.speed ω i ∉ A).image Q
  let I := P.unpaired ω Q L N T H K M B
  let R (a : ℝ × ℝ × Bool) := P.classPart ω Q N (fun i => a.2.2=true →
    ¬P.LongLine ω Q N B i) a.1
  let S (a : ℝ × ℝ × Bool) := P.classPart ω Q N (fun i => a.2.2=false →
    ¬P.LongLine ω Q N B i) a.2.1
  let W (a : ℝ × ℝ × Bool) := P.observedClass ω Q L N T a.1 a.2.1
  have hy : Y.card ≤ V*(3*T) := by
    apply card_image_le.trans
    rw [Tail.size_axis,show V*(3*T) = 3*N by unfold N;ring]
    have hn : 0 < N := Nat.mul_pos (Nat.succ_pos _) hT
    omega
  have hz : 4*r*V*Z.card < 3*T := by
    rw [mul_assoc V] at hZ
    exact (Nat.mul_le_mul_left _ card_image_le).trans_lt
      ((Nat.lt_of_mul_lt_mul_left hZ).trans_le (by omega))
  have hr (a) (_ : a ∈ U) :
      (R a).card ≤ V*(3*T) ∧ (S a).card ≤ V*(3*T) ∧
        (LineBound (R a) B ∨ LineBound (S a) B) := by
    refine ⟨(card_le_card part_subset).trans hy,
      (card_le_card part_subset).trans hy,?_⟩
    cases h : a.2.2 with
    | true => exact Or.inl (P.part_cap ω Q _ B _ (fun _ h' => h' h))
    | false => exact Or.inr (P.part_cap ω Q _ B _ (fun _ h' => h' h))
  have hg (i : ℕ) (_ : i < 3*T) : (labels L D ((i:ℤ)-T)).card ≤ 2*L+1 :=
    card_image_le.trans (Tail.size_axis _).le
  have hv {w : ℤ × ℤ} (hw : w ∈ I) : w.1 ∈ Tail.axis N ∧ w.2 ∈ Tail.axis N :=
    mem_product.mp (mem_filter.mp (mem_filter.mp hw).1).1
  have hi : Set.InjOn (paired Q) ↑I := by
    intro a ha b hb hab
    exact Prod.ext (hQ.injective (hv ha).1 (hv hb).1 (congrArg Prod.fst hab))
      (hQ.injective (hv ha).2 (hv hb).2 (congrArg Prod.snd hab))
  have hh : r*I.card < (3*T)^2 := by
    refine h₀ (Y:=Y) (s:=P.partner ω N Q) (W:=W) hy hr hz (hB.trans_le (by omega)) hg hi ?_
    intro w hw
    obtain ⟨h₁,h₂⟩ := hv hw
    obtain ⟨hw,hn⟩ := mem_filter.mp hw
    refine ⟨mem_product.mpr ⟨mem_image_of_mem Q h₁,mem_image_of_mem Q h₂⟩,?_,
      hQ.book he hT h₁ h₂ (mem_filter.mp hw).2⟩
    by_cases h₁' : P.speed ω w.1 ∈ A
    · right
      by_cases h₂' : P.speed ω w.2 ∈ A
      · right
        obtain ⟨b,hb,hb'⟩ : ∃ b : Bool,
            (b=true → ¬P.LongLine ω Q N B w.1) ∧ (b=false → ¬P.LongLine ω Q N B w.2) := by
          by_cases hu : P.LongLine ω Q N B w.1
          · exact ⟨false,by simp,fun _ h => hn (Or.inl ⟨hu,h⟩)⟩
          exact ⟨true,fun _ => hu,by simp⟩
        refine ⟨(P.speed ω w.1,P.speed ω w.2,b),mem_product.mpr
          ⟨h₁',mem_product.mpr ⟨h₂',mem_univ _⟩⟩,
          part_mem h₁ rfl hb,
          part_mem h₂ rfl hb',
          mem_image_of_mem (paired Q) (mem_filter.mpr ⟨hw,rfl,rfl⟩),?_⟩
        exact fun h => hn (Or.inr (h.mono (Subset.refl _) (by omega)))
      exact Or.inl (mem_image_of_mem Q (mem_filter.mpr ⟨h₂,h₂'⟩))
    exact Or.inl (mem_image_of_mem Q (mem_filter.mpr ⟨h₁,h₁'⟩))
  unfold r at hh
  rw [mul_assoc,mul_pow] at hh
  exact Nat.lt_of_mul_lt_mul_left hh

end Flow

end Directions.BandGap.Lift.Rank.Wild
