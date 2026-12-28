module

public import Directions.Conic.LoomPartners

/-!
A predictor sees the observer and the block of a crossing and predicts
the color of the other endpoint. Colors can change arbitrarily between
blocks. If monochromatic crossings are scarce, successes are scarce too.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers
variable {P : Finset ℂ} {D n L q b k : ℕ} {x y : ℂ}
    {E T : Finset (ℂ × ℂ)} {e f : ℂ × ℂ} {α : Type*} {c g : ℕ → ℂ → α}

def monoEdges (P : Finset ℂ) (L : ℕ) (c : ℕ → ℂ → α) :=
  (pairs P).filter fun e => c (groupOf P L e) e.1 = c (groupOf P L e) e.2

def predicted (P : Finset ℂ) (L : ℕ) (c g : ℕ → ℂ → α) :=
  (pairs P).filter fun e => c (groupOf P L e) e.1 = g (groupOf P L e) e.2 ∨
    c (groupOf P L e) e.2 = g (groupOf P L e) e.1

def sameSource (P : Finset ℂ) (L : ℕ) (T : Finset (ℂ × ℂ)) (e : ℂ × ℂ) :=
  ∃ f ∈ T, groupOf P L f = groupOf P L e ∧ (f.1 = e.1 ∨ f.1 = e.2)

theorem from_source (hp : Regular P) (he : e ∈ pairs P) (hf : f ∈ pairs P)
    (hs : (x=e.1 ∨ x=e.2) ∧ (x=f.1 ∨ x=f.2))
    (ht : tick P e.1 e.2 = tick P f.1 f.2) : e=f := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp he
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hf
  obtain ⟨he₁,he₂⟩ := mem_product.mp h₁
  obtain ⟨hf₁,hf₂⟩ := mem_product.mp h₃
  have he' : Edge P (tick P f.1 f.2) e.1 e.2 :=
    ⟨he₁,he₂,ne_of_apply_ne _ h₂.ne,ht⟩
  have hf' : Edge P (tick P f.1 f.2) f.1 f.2 :=
    ⟨hf₁,hf₂,ne_of_apply_ne _ h₄.ne,rfl⟩
  rcases hs with ⟨h|h,j|j⟩
  · have ha := h.symm.trans j
    rw [ha] at he'
    exact Prod.ext ha (hp.unique he' hf')
  · have ha := h.symm.trans j
    rw [ha] at he' h₂
    rw [hp.unique he' hf'.flip] at h₂
    exact False.elim (h₄.not_gt h₂)
  · have ha := h.symm.trans j
    rw [ha] at he' h₂
    rw [hp.unique he'.flip hf'] at h₂
    exact False.elim (h₄.not_gt h₂)
  have ha := h.symm.trans j
  rw [ha] at he'
  exact Prod.ext (hp.unique he'.flip hf'.flip) ha

theorem loss_le (hp : Regular P) (hl : 0 < L) (hE : E ⊆ pairs P)
    (T : Finset (ℂ × ℂ)) :
    (E.filter (sameSource P L T)).card ≤ T.card*L := by
  let S := E.filter (sameSource P L T)
  have h (e) (he : e ∈ S) : ∃ f ∈ T, groupOf P L f = groupOf P L e ∧
      (f.1=e.1 ∨ f.1=e.2) := (mem_filter.mp he).2
  choose! F hF h₀ h₁ using h
  have hs : S.card ≤ (T ×ˢ range L).card := by
    apply card_le_card_of_injOn (fun e => (F e,tick P e.1 e.2 % L))
    · exact fun e he => mem_product.mpr ⟨hF e he,mem_range.mpr (Nat.mod_lt _ hl)⟩
    intro e he f hf h
    obtain ⟨h₂,h₃⟩ := Prod.mk.inj h
    have h₄ := h₁ e he
    rw [h₂] at h₄
    apply from_source hp (hE (mem_filter.mp he).1) (hE (mem_filter.mp hf).1) ⟨h₄,h₁ f hf⟩
    have h₅ := (h₀ e he).symm.trans ((congrArg (groupOf P L) h₂).trans (h₀ f hf))
    unfold groupOf at h₅
    have h₆ := Nat.mod_add_div (tick P e.1 e.2) L
    rw [h₃,h₅,Nat.mod_add_div] at h₆
    exact h₆.symm
  simpa using hs

theorem one_catalog {i j w : ℕ} [Inhabited α] {S : Finset α}
    (g : α → Finset ℂ × Finset ℂ)
    (h : ∀ a ∈ S, (g a).1 ⊆ P ∧ (g a).2 ⊆ P ∧
      (still P (g a).1 i j ∨ still P (g a).2 i j))
    (hw : ∑ a ∈ S, ((g a).1.card + (g a).2.card) ≤ w*P.card)
    (hc : ∀ e ∈ E, ∃ a ∈ S, e.1 ∈ (g a).1 ∧ e.2 ∈ (g a).2) :
    OneScreen P i j w E := by
  refine ⟨S.image g,?_,?_,?_⟩
  · have hh (f) (hf : f ∈ S.image g) : ∃ a ∈ S, g a = f := mem_image.mp hf
    choose! z hz he using hh
    apply le_trans _ hw
    apply sum_le_sum_of_injOn z _ (image_subset_iff.mpr hz) _ (fun _ _ _ => Nat.zero_le _)
    · intro f hf f' hf' e
      rw [←he _ hf,←he _ hf',e]
    intro f hf
    rw [he _ hf]
  · intro f hf
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    exact h _ ha
  intro e he
  obtain ⟨a,ha,h₁,h₂⟩ := hc e he
  exact ⟨g a,mem_image_of_mem g ha,h₁,h₂⟩

def firstHits (P : Finset ℂ) (L b : ℕ) (T : Finset (ℂ × ℂ)) :=
  P.filter fun x => ¬∃ e ∈ T, groupOf P L e=b ∧ e.1=x

theorem fiber_still (hp : Regular P) (L b : ℕ) (c : ℕ → ℂ → α) (a : α) :
    still P ((firstHits P L b (monoEdges P L c)).filter fun x => c b x = a) (b*L) ((b+1)*L) := by
  have h (x y) (hx : x ∈ firstHits P L b (monoEdges P L c))
      (hy : y ∈ firstHits P L b (monoEdges P L c)) (he : c b x = c b y)
      (hm : meeting P (b*L) ((b+1)*L) x y) : False := by
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    have hg : groupOf P L (x,y) = b := Nat.div_eq_of_lt_le hm.2.1 hm.2.2
    apply hh
    refine ⟨(x,y),mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨hx,(mem_filter.mp hy).1⟩,hm.1⟩,?_⟩,hg,rfl⟩
    rw [hg]
    exact he
  intro x hx y hy hne ht
  obtain ⟨hx,h₁⟩ := mem_filter.mp hx
  obtain ⟨hy,h₂⟩ := mem_filter.mp hy
  rcases lt_or_gt_of_ne
      (hp.re_ne (mem_filter.mp hx).1 (mem_filter.mp hy).1 hne) with hl|hl
  · exact h _ _ hx hy (h₁.trans h₂.symm) ⟨hl,ht⟩
  rw [tick_symm] at ht
  exact h _ _ hy hx (h₂.trans h₁.symm) ⟨hl,ht⟩

theorem prediction_cover (hp : Regular P) (c g : ℕ → ℂ → α) (L : ℕ) :
    OneEnclosed P ((predicted P L c g).filter fun e =>
      ¬sameSource P L (monoEdges P L c) e) L 4 := by
  intro b
  let _ : Inhabited α := ⟨c b 0⟩
  let U := firstHits P L b (monoEdges P L c)
  let S := P.image (c b)
  let A (a : α) := U.filter fun x => c b x = a
  let B (a : α) := P.filter fun x => g b x = a
  let F (z : α × Bool) := if z.2 then (A z.1,B z.1) else (B z.1,A z.1)
  have ha (a : α) : A a ⊆ P := (filter_subset ..).trans (filter_subset ..)
  have hb (a : α) : B a ⊆ P := filter_subset ..
  apply one_catalog (S:=S ×ˢ (univ : Finset Bool)) F
  · rintro ⟨a,d⟩ _
    cases d
    · exact ⟨hb a,ha a,.inr (fiber_still hp L b c a)⟩
    exact ⟨ha a,hb a,.inl (fiber_still hp L b c a)⟩
  · have h₁ : (∑ a ∈ S, (A a).card) ≤ P.card := by
      unfold A
      rw [sum_card_fiberwise_eq_card_filter U S (c b)]
      exact (card_filter_le ..).trans (card_filter_le ..)
    have h₂ : (∑ a ∈ S, (B a).card) ≤ P.card := by
      unfold B
      rw [sum_card_fiberwise_eq_card_filter P S (g b)]
      exact card_filter_le ..
    rw [sum_product]
    simp only [F,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,sum_add_distrib]
    omega
  intro e he
  have h₀ := group_slice he
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (mem_inter.mp he).1
  obtain ⟨h₁,h₃⟩ := mem_filter.mp h₁
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp h₁).1
  rw [h₀] at h₃
  unfold sameSource at h₂
  rw [h₀] at h₂
  rcases h₃ with h|h
  · have hx' : e.1 ∈ U := mem_filter.mpr ⟨hx,fun ⟨f,hf,h₄,h₅⟩ =>
      h₂ ⟨f,hf,h₄,.inl h₅⟩⟩
    exact ⟨(_,true),mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩,
      mem_filter.mpr ⟨hx',rfl⟩,mem_filter.mpr ⟨hy,h.symm⟩⟩
  have hy' : e.2 ∈ U := mem_filter.mpr ⟨hy,fun ⟨f,hf,h₄,h₅⟩ =>
    h₂ ⟨f,hf,h₄,.inr h₅⟩⟩
  exact ⟨(_,false),mem_product.mpr ⟨mem_image_of_mem _ hy,mem_univ _⟩,
    mem_filter.mpr ⟨hx,h.symm⟩,mem_filter.mpr ⟨hy',rfl⟩⟩

theorem forecast (α : Type*) (hd : 2 ≤ D) (hq : 0 < q) :
    ∃ L N : ℕ, 0 < L ∧ ∀ P : Finset ℂ, Regular P → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D →
      ∀ c g : ℕ → ℂ → α,
        q*(predicted P L c g).card < P.card^2 + q*(monoEdges P L c).card*L := by
  obtain ⟨L,N,hl,hu⟩ := one_sparse hd hq 4
  refine ⟨L,N,hl,?_⟩
  intro P hp hn hm he c g
  let T := monoEdges P L c
  let E := predicted P L c g
  have hs : E ⊆ pairs P := filter_subset ..
  have h₁ := hu P hp hn hm he _ ((filter_subset ..).trans hs) (prediction_cover hp c g L)
  have h₂ := loss_le hp hl hs T
  have h₃ := card_filter_add_card_filter_not (s:=E) (sameSource P L T)
  change q*(E.filter fun e => ¬sameSource P L T e).card < _ at h₁
  change q*E.card < P.card^2 + q*T.card*L
  linarith only [h₁,Nat.mul_le_mul_left q h₂,congrArg (q*·) h₃]

theorem constant_mono_bound (P : Finset ℂ) (c : ℂ → α)
    (hc : ∀ a, (P.filter fun x => c x = a).card ≤ k) (L : ℕ) :
    (monoEdges P L (fun _ => c)).card ≤ P.card*k := by
  let T := monoEdges P L (fun _ => c)
  have hm : Set.MapsTo (Prod.fst : ℂ × ℂ → ℂ) ↑T ↑P :=
    fun _ h => (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have hs (x) (_ : x ∈ P) : (T.filter fun e => e.1 = x).card ≤ k := by
    apply le_trans _ (hc (c x))
    apply card_le_card_of_injOn Prod.snd
    · intro e he
      obtain ⟨ha,hb⟩ := mem_filter.mp he
      obtain ⟨hd,he'⟩ := mem_filter.mp ha
      rw [← hb]
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hd).1).2,he'.symm⟩
    intro e he f hf h
    exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) h
  change T.card ≤ P.card*k
  rw [card_eq_sum_card_fiberwise hm]
  exact (sum_le_sum hs).trans_eq (sum_const_nat (fun _ _ => rfl))

theorem color_unpredictable (α : Type*) (hd : 2 ≤ D) (hq : 0 < q) :
    ∃ L N : ℕ, 0 < L ∧ ∀ P : Finset ℂ, Regular P → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D →
      ∀ c : ℂ → α, (∀ a, 2*q*(P.filter fun x => c x = a).card*L ≤ P.card) →
      ∀ g : ℕ → ℂ → α, q*(predicted P L (fun _ => c) g).card < P.card^2 := by
  obtain ⟨L,N,hl,hu⟩ := forecast α hd (show 0 < 2*q by omega)
  refine ⟨L,N,hl,?_⟩
  intro P hp hn hm he c hc g
  let k := P.card/(2*q*L)
  have hk : ∀ a, (P.filter fun x => c x = a).card ≤ k := by
    intro a
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2*q*L)).mpr
    rw [← mul_assoc,mul_comm _ (2*q)]
    exact hc a
  have h₁ := hu P hp hn hm he (fun _ => c) g
  have h₂ := constant_mono_bound P c hk L
  have h₃ : 2*q*L*k ≤ P.card := Nat.mul_div_le ..
  linarith only [h₁,Nat.mul_le_mul_left (2*q*L) h₂,Nat.mul_le_mul_left P.card h₃]


end Directions.Wiring.Sectors
