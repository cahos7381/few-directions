module

public import Directions.Conic.LoomSpeed

/-!
Near one endpoint of almost every crossing one can insert two chains,
one on the inside and the other on the outside of the original edge.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers
variable {P A B X V U : Finset ℂ} {i j t k u p r s C D a b w q n L H : ℕ}
    {x y z : ℂ} {e : ℂ × ℂ} {d : Bool} {E : Finset (ℂ × ℂ)}

def localBefore (P : Finset ℂ) (i j H : ℕ) (d : Bool) (x : ℂ) :=
  (before P i j d x).filter fun U => ∀ z ∈ U, zone P i j H z = zone P i j H x

def arm (P : Finset ℂ) (i j H : ℕ) (d : Bool) (x : ℂ) :=
  (localBefore P i j H d x).sup card

theorem arm_attaining (P : Finset ℂ) (i j H : ℕ) (d : Bool) (x : ℂ) :
    ∃ U ∈ localBefore P i j H d x, arm P i j H d x = U.card := by
  apply exists_mem_eq_sup
  exact ⟨∅,mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),by simp [Clique]⟩,by simp⟩⟩

theorem arm_step (hp : Regular P) (hx : x ∈ P) (hy : y ∈ P)
    (he : zone P i j H x = zone P i j H y) (h : faced P i j d x y) :
    arm P i j H d x < arm P i j H d y := by
  obtain ⟨U,hu,heq⟩ := arm_attaining P i j H d x
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hu,hc,hf⟩ := mem_filter.mp hu
  have hs := mem_powerset.mp hu
  have hv : insert x U ∈ localBefore P i j H d y := by
    refine mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hx hs),clique_step hc hf,?_⟩,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with hz|hz
      · rwa [hz]
      exact faced_compose hp (hs hz) hx hy (hf _ hz) h
    intro z hz
    rcases mem_insert.mp hz with hz|hz
    · rwa [hz]
    exact (hu' _ hz).trans he
  have hne : x ∉ U := fun hx => faced_ne (hf x hx) rfl
  apply lt_of_lt_of_le _ (le_sup (f:=card) hv)
  rw [heq,card_insert_of_notMem hne]
  omega

def layer (P : Finset ℂ) (i j H : ℕ) (c : ℕ × Bool × ℕ) :=
  P.filter fun x => zone P i j H x = c.1 ∧ arm P i j H c.2.1 x = c.2.2

theorem layer_still (hp : Regular P) (i j H : ℕ) (c : ℕ × Bool × ℕ) :
    still P (layer P i j H c) i j := by
  obtain ⟨a,d,b⟩ := c
  intro x hx y hy hne ht
  obtain ⟨hx,h₁,h₂⟩ := mem_filter.mp hx
  obtain ⟨hy,h₃,h₄⟩ := mem_filter.mp hy
  have hh (u v) (hu : u ∈ P) (hv : v ∈ P)
      (he : zone P i j H u = zone P i j H v) (ha : meeting P i j u v) :
      arm P i j H d u ≠ arm P i j H d v := by
    cases d
    · exact (arm_step hp hv hu he.symm (d:=false) ha).ne'
    exact (arm_step hp hu hv he (d:=true) ha).ne
  rcases lt_or_gt_of_ne (hp.re_ne hx hy hne) with hl|hl
  · exact hh _ _ hx hy (h₁.trans h₃.symm) ⟨hl,ht⟩ (h₂.trans h₄.symm)
  rw [tick_symm] at ht
  exact hh _ _ hy hx (h₃.trans h₁.symm) ⟨hl,ht⟩ (h₄.trans h₂.symm)

def Balanced (P : Finset ℂ) (i j H k : ℕ) (x : ℂ) :=
  ∀ d, k ≤ arm P i j H d x

theorem layer_matrix (hp : Regular P) (hij : i ≤ j) (hh : j-i < q*(H+1))
    (hc : ∀ e ∈ E, e.1 ∈ P ∧ e.2 ∈ P ∧
      ¬Balanced P i j H k e.1 ∧ ¬Balanced P i j H k e.2) :
    Screen P i j (2*(4*q*k)^2) E := by
  let S := range (2*q) ×ˢ ((univ : Finset Bool) ×ˢ range k)
  let g := fun z : (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) =>
    (layer P i j H z.1,layer P i j H z.2)
  apply catalog (S:=S ×ˢ S) g
  · exact fun z _ => ⟨filter_subset ..,filter_subset ..,
      layer_still hp _ _ _ _,layer_still hp _ _ _ _⟩
  · apply le_trans (b:=(∑ _ ∈ S ×ˢ S, (P.card+P.card)))
    · exact sum_le_sum fun z _ => Nat.add_le_add
        (card_le_card (filter_subset ..)) (card_le_card (filter_subset ..))
    simp only [S,sum_const,smul_eq_mul,card_product,card_range,card_univ,Fintype.card_bool]
    exact le_of_eq (by ring)
  have hs (z) (hz : z ∈ P) (hn : ¬Balanced P i j H k z) : ∃ c ∈ S, z ∈ layer P i j H c := by
    unfold Balanced at hn
    push Not at hn
    obtain ⟨d,hd⟩ := hn
    refine ⟨(_,d,_),mem_product.mpr ⟨mem_range.mpr (zone_lt hp hz hij hh),
      mem_product.mpr ⟨mem_univ d,mem_range.mpr hd⟩⟩,mem_filter.mpr ⟨hz,rfl,rfl⟩⟩
  intro e he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc _ he
  obtain ⟨a,ha,hx⟩ := hs _ h₁ h₃
  obtain ⟨b,hb,hy⟩ := hs _ h₂ h₄
  exact ⟨(_, _),mem_product.mpr ⟨ha,hb⟩,hx,hy⟩

def RichEnd (P : Finset ℂ) (i j k : ℕ) (x y : ℂ) :=
  ∃ U ⊆ P, ∃ V ⊆ P, k ≤ U.card ∧ k ≤ V.card ∧ Clique P i j U ∧ Clique P i j V ∧
    (((∀ u ∈ U, meeting P i j u x) ∧ (∀ v ∈ V, meeting P i j x v ∧ meeting P i j v y)) ∨
     ((∀ u ∈ U, meeting P i j x u ∧ meeting P i j u y) ∧ (∀ v ∈ V, meeting P i j y v)))

theorem balanced_witness (h : Balanced P i j H k x) (d : Bool) :
    ∃ U ⊆ P, k ≤ U.card ∧ Clique P i j U ∧
      (∀ z ∈ U, faced P i j d z x) ∧ (∀ z ∈ U, zone P i j H z = zone P i j H x) := by
  obtain ⟨U,hu,heq⟩ := arm_attaining P i j H d x
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hu,hc,hf⟩ := mem_filter.mp hu
  exact ⟨U,mem_powerset.mp hu,(h d).trans_eq heq,hc,hf,hu'⟩

theorem rich_of_apart (hp : Regular P) (hx : x ∈ P) (hy : y ∈ P)
    (he : Apart P i j H x y) (hb : Balanced P i j H k x ∨ Balanced P i j H k y) :
    RichEnd P i j k x y := by
  rcases hb with hb|hb
  · obtain ⟨U,hu,h₁,h₂,h₃,_⟩ := balanced_witness hb true
    obtain ⟨V,hv,h₄,h₅,h₆,h₇⟩ := balanced_witness hb false
    exact ⟨U,hu,V,hv,h₁,h₄,h₂,h₅,.inl ⟨h₃,fun v h =>
      ⟨h₆ _ h,near_left hp hx hy (hv h) he (h₆ _ h) (h₇ _ h)⟩⟩⟩
  obtain ⟨U,hu,h₁,h₂,h₃,h₇⟩ := balanced_witness hb true
  obtain ⟨V,hv,h₄,h₅,h₆,_⟩ := balanced_witness hb false
  exact ⟨U,hu,V,hv,h₁,h₄,h₂,h₅,.inr ⟨fun u h =>
    ⟨near_right hp hx hy (hu h) he (h₃ _ h) (h₇ _ h),h₃ _ h⟩,h₆⟩⟩

def WeakEnd (P : Finset ℂ) (L k : ℕ) (e : ℂ × ℂ) :=
  ¬RichEnd P (groupOf P L e*L) ((groupOf P L e+1)*L) k e.1 e.2

def WideEdge (P : Finset ℂ) (L H : ℕ) (e : ℂ × ℂ) :=
  Apart P (groupOf P L e*L) ((groupOf P L e+1)*L) H e.1 e.2

def weakPairs (P : Finset ℂ) (L k : ℕ) := (pairs P).filter (WeakEnd P L k)

def snugPairs (P : Finset ℂ) (L H : ℕ) := (pairs P).filter fun e => ¬WideEdge P L H e

theorem weak_wide_enclosed (hp : Regular P) (hh : L < q*(H+1)) (k : ℕ) :
    Enclosed P ((weakPairs P L k).filter (WideEdge P L H)) L (2*(4*q*k)^2) := by
  intro b
  have hij : b*L ≤ (b+1)*L := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hh' : (b+1)*L-b*L < q*(H+1) := by simpa [Nat.add_mul] using hh
  apply layer_matrix hp hij hh'
  intro e he
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (mem_inter.mp he).1
  obtain ⟨h₁,h₃⟩ := mem_filter.mp h₁
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp h₁).1
  unfold WideEdge at h₂
  unfold WeakEnd at h₃
  rw [group_slice he] at h₂ h₃
  exact ⟨hx,hy,fun h => h₃ (rich_of_apart hp hx hy h₂ (.inl h)),
    fun h => h₃ (rich_of_apart hp hx hy h₂ (.inr h))⟩

theorem snugPairs_le (hp : Regular P) (hl : 0 < L) (hn : L ≤ P.card)
    (hm : (lines P).card ≤ D*P.card) (hh : 4*q*(D+1)*H ≤ L) :
    2*q*(snugPairs P L H).card ≤ P.card^2 := by
  let a := D*P.card/L+1
  have ha : D*P.card < a*L := (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self _)
  have he : a*L ≤ (D+1)*P.card := by
    unfold a
    rw [add_mul,one_mul]
    exact (Nat.add_le_add (Nat.div_mul_le_self _ _) hn).trans_eq (by ring)
  have hs : (snugPairs P L H).card ≤ a*(P.card*(2*H)) := by
    apply (slice_count hp (filter_subset ..) (hm.trans ha.le) hl).trans
    rw [← card_range a,← sum_const_nat (s:=range a) (m:=P.card*(2*H)) (fun _ _ => rfl),card_range]
    apply sum_le_sum
    intro b _
    apply le_trans _ (snug_size hp (Nat.mul_le_mul_right L (Nat.le_succ b)) H)
    apply card_le_card
    intro e he
    have h := (mem_filter.mp (mem_inter.mp he).1).2
    unfold WideEdge at h
    rw [group_slice he] at h
    exact mem_filter.mpr ⟨(mem_inter.mp he).2,h⟩
  have he' := (Nat.mul_le_mul_left a hh).trans he
  apply Nat.le_of_mul_le_mul_left _ (show 0 < D+1 by omega)
  linarith only [Nat.mul_le_mul_left (2*q*(D+1)) hs,Nat.mul_le_mul_left P.card he']

theorem surrounded (hd : 2 ≤ D) (hq : 0 < q) (k : ℕ) :
    ∃ L N : ℕ, 0 < L ∧ ∀ P : Finset ℂ, Regular P → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D →
        q*(weakPairs P L k).card < P.card^2 := by
  let M := 4*q*(D+1)
  have hM : 0 < M := by unfold M;positivity
  obtain ⟨L,N,hl,hu⟩ := sparse hd (show 0 < 2*q by omega) (2*(4*M*k)^2)
  let H := L/M
  have hh : L < M*(H+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self _)
  refine ⟨L,N+L,hl,?_⟩
  intro P hp hn hm he
  have h₁ := hu P hp (by omega) hm he _ ((filter_subset ..).trans (filter_subset ..))
    (weak_wide_enclosed hp hh k)
  have h₂ := snugPairs_le hp hl (by omega) hm (show 4*q*(D+1)*H ≤ L from Nat.mul_div_le ..)
  have hs : weakPairs P L k ⊆ (weakPairs P L k).filter (WideEdge P L H) ∪ snugPairs P L H := by
    intro e h
    by_cases hf : WideEdge P L H e
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hf⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp h).1,hf⟩)
  have h₃ := (card_le_card hs).trans (card_union_le ..)
  unfold weakPairs at h₃ ⊢
  linarith only [h₁,h₂,Nat.mul_le_mul_left (2*q) h₃]


end Directions.Wiring.Sectors
