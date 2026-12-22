import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Zorn
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Reduced products of Boolean algebras: `ω` against `ω₁`

`D j` (`j : ℕ × ι`, `ι` of type `ω₁`) are arbitrary nontrivial Boolean algebras, `E x` (`x : ℕ`)
are Boolean algebras each with a countable dense set `d x : Λ x → E x`.
Then `∏ D j / fin` and `∏ E x / fin` are not isomorphic.
-/

open Set

namespace KatowiceBA

variable {J : Type*} {D : J → Type*} [∀ j, BooleanAlgebra (D j)]

/-- `s ≤ t` at all but finitely many coordinates. -/
def Al (s t : ∀ j, D j) : Prop := {j | ¬ s j ≤ t j}.Finite

/-- Finite support. -/
def Sm (s : ∀ j, D j) : Prop := {j | s j ≠ ⊥}.Finite

lemma Al.of_le {s t : ∀ j, D j} (h : ∀ j, s j ≤ t j) : Al s t := by
  have : {j | ¬ s j ≤ t j} = ∅ := by ext j; simp [h j]
  unfold Al; rw [this]; exact finite_empty

lemma Al.trans {a b c : ∀ j, D j} (h : Al a b) (k : Al b c) : Al a c :=
  (h.union k).subset fun j hj => by
    by_contra hn
    simp only [mem_union, mem_setOf_eq, not_or, not_not] at hn
    exact hj (hn.1.trans hn.2)

lemma Al.inf {a b c : ∀ j, D j} (h : Al a b) (k : Al a c) : Al a (b ⊓ c) :=
  (h.union k).subset fun j hj => by
    by_contra hn
    simp only [mem_union, mem_setOf_eq, not_or, not_not] at hn
    exact hj (le_inf hn.1 hn.2)

lemma Al.sm {a b : ∀ j, D j} (h : Al a b) (hb : Sm b) : Sm a :=
  (h.union hb).subset fun j hj => by
    by_contra hn
    simp only [mem_union, mem_setOf_eq, not_or, not_not] at hn
    exact hj (le_bot_iff.mp (hn.2 ▸ hn.1))

lemma Al.of_sm {a : ∀ j, D j} (h : Sm a) (b : ∀ j, D j) : Al a b :=
  h.subset fun j hj ha => hj (by rw [ha]; exact bot_le)

lemma sm_bot : Sm (⊥ : ∀ j, D j) := by simp [Sm]

lemma Sm.mono {a b : ∀ j, D j} (h : ∀ j, a j ≤ b j) (hb : Sm b) : Sm a := (Al.of_le h).sm hb

lemma Al.inf_sm {a b a' b' : ∀ j, D j} (h : Al a a') (k : Al b b') (hf : Sm (a' ⊓ b')) :
    Sm (a ⊓ b) :=
  Al.sm (Al.inf ((Al.of_le fun _ => inf_le_left).trans h)
    ((Al.of_le fun _ => inf_le_right).trans k)) hf

open Classical in
/-- Characteristic function of a set of coordinates. -/
noncomputable def ind (A : Set J) : ∀ j, D j := fun j => if j ∈ A then ⊤ else ⊥

lemma ind_mem {A : Set J} {j : J} (h : j ∈ A) : (ind A : ∀ j, D j) j = ⊤ := by simp [ind, h]
lemma ind_not {A : Set J} {j : J} (h : j ∉ A) : (ind A : ∀ j, D j) j = ⊥ := by simp [ind, h]

lemma ind_mono {A B : Set J} (h : A ⊆ B) (j : J) :
    (ind A : ∀ j, D j) j ≤ (ind B : ∀ j, D j) j := by
  by_cases hj : j ∈ A
  · rw [ind_mem (h hj)]; exact le_top
  · rw [ind_not hj]; exact bot_le

lemma al_ind [∀ j, Nontrivial (D j)] {A B : Set J} (h : Al (ind A : ∀ j, D j) (ind B)) :
    (A \ B).Finite :=
  h.subset fun j hj => by
    change ¬ _
    rw [ind_mem hj.1, ind_not hj.2]
    exact fun h => bot_ne_top (le_antisymm bot_le h)

lemma sm_ind [∀ j, Nontrivial (D j)] {A : Set J} (h : Sm (ind A : ∀ j, D j)) : A.Finite :=
  h.subset fun j hj => by
    change _ ≠ _
    rw [ind_mem hj]; exact top_ne_bot

lemma sm_ind_inf {A B : Set J} (h : (A ∩ B).Finite) :
    Sm ((ind A : ∀ j, D j) ⊓ ind B) :=
  h.subset fun j hj => by
    by_contra hn
    apply hj
    by_cases hA : j ∈ A
    · have hB : j ∉ B := fun hB => hn ⟨hA, hB⟩
      change _ ⊓ (ind B : ∀ j, D j) j = ⊥
      rw [ind_not hB]; exact inf_bot_eq _
    · change (ind A : ∀ j, D j) j ⊓ _ = ⊥
      rw [ind_not hA]; exact bot_inf_eq _

/-- Trimming an almost disjoint family. -/
lemma trim {E : ℕ → Type*} [∀ x, BooleanAlgebra (E x)] {K : Type*} (enc : K → ℕ)
    (henc : Function.Injective enc) (A : K → ∀ x, E x) (hA : ∀ i j, i ≠ j → Sm (A i ⊓ A j)) :
    ∃ G : K → ∀ x, E x, (∀ i j, i ≠ j → ∀ x, Disjoint (G i x) (G j x)) ∧
      (∀ i x, G i x ≠ ⊥ → enc i ≤ x) ∧ (∀ i x, G i x ≤ A i x) ∧ ∀ i, Al (A i) (G i) := by
  classical
  have hfin : ∀ i, {j | enc j < enc i}.Finite := fun i =>
    (finite_Iio (enc i)).preimage henc.injOn
  let G : K → ∀ x, E x := fun i x =>
    if enc i ≤ x then A i x \ (hfin i).toFinset.sup (fun j => A j x) else ⊥
  have hG : ∀ i x, G i x ≤ A i x := by
    intro i x
    by_cases h : enc i ≤ x
    · simp only [G, if_pos h]; exact sdiff_le
    · simp only [G, if_neg h]; exact bot_le
  have key : ∀ i j, enc i < enc j → ∀ x, Disjoint (G i x) (G j x) := by
    intro i j hij x
    by_cases h : enc j ≤ x
    · have h1 : A i x ≤ (hfin j).toFinset.sup (fun j => A j x) :=
        Finset.le_sup (f := fun j => A j x) ((hfin j).mem_toFinset.2 hij)
      have h2 : G j x = A j x \ (hfin j).toFinset.sup (fun j => A j x) := by
        simp only [G, if_pos h]
      rw [h2]
      exact (Disjoint.mono (hG i x) (sdiff_le_sdiff_left h1) disjoint_sdiff_self_right)
    · have h2 : G j x = ⊥ := by simp only [G, if_neg h]
      rw [h2]; exact disjoint_bot_right
  refine ⟨G, ?_, ?_, hG, ?_⟩
  · intro i j hij x
    rcases lt_trichotomy (enc i) (enc j) with h | h | h
    · exact key i j h x
    · exact (hij (henc h)).elim
    · exact (key j i h x).symm
  · intro i x hx
    by_contra h
    exact hx (by simp only [G, if_neg h])
  · intro i
    refine ((finite_Iio (enc i)).union ((hfin i).biUnion (t := fun j => {x | (A i ⊓ A j) x ≠ ⊥})
      fun j hj => hA i j (fun h => (h ▸ hj : enc j < enc j).ne rfl))).subset ?_
    intro x hx
    by_contra hn
    simp only [mem_union, mem_Iio, mem_iUnion, mem_setOf_eq, not_or, not_lt, not_exists,
      ne_eq, not_not] at hn
    apply hx
    have h2 : G i x = A i x \ (hfin i).toFinset.sup (fun j => A j x) := by
      simp only [G, if_pos hn.1]
    rw [h2, sdiff_eq_left.2]
    rw [Finset.disjoint_sup_right]
    intro j hj
    exact disjoint_iff.2 (hn.2 j ((hfin i).mem_toFinset.1 hj))

section order
variable {ι : Type*} [LinearOrder ι]

lemma countable_bdd [Uncountable ι] (hI : ∀ a : ι, (Iic a).Countable) {C : Set ι}
    (hC : C.Countable) : ∃ d, ∀ c ∈ C, c < d := by
  by_contra h
  push Not at h
  have : (univ : Set ι) ⊆ ⋃ c ∈ C, Iic c := fun d _ => by
    obtain ⟨c, hc, hd⟩ := h d
    exact mem_biUnion hc hd
  exact not_countable_univ ((hC.biUnion fun c _ => hI c).mono this)

lemma countable_prod_bdd [Uncountable ι] (hI : ∀ a : ι, (Iic a).Countable) {T : Set (ℕ × ι)}
    (hT : T.Countable) : ∃ d, ∀ x ∈ T, x.2 < d := by
  obtain ⟨d, hd⟩ := countable_bdd hI (hT.image Prod.snd)
  exact ⟨d, fun x hx => hd _ (mem_image_of_mem _ hx)⟩

variable {D : ℕ × ι → Type*} [∀ j, BooleanAlgebra (D j)]

/-- Tail separation. -/
lemma tail_separation [Uncountable ι] (hI : ∀ a : ι, (Iic a).Countable)
    (U V : ι → ∀ j, D j) (hU : ∀ a, {j | U a j ≠ ⊥}.Countable) (hV : ∀ a, {j | V a j ≠ ⊥}.Countable)
    (h1 : ∀ d, ∃ b, ∀ a ≥ b, {j | U a j ≠ ⊥ ∧ j.2 < d}.Finite)
    (h2 : ∀ W, ∃ b, ∀ a ≥ b, Al (U a) W → Al (V a) W) :
    ∃ b, ∀ a ≥ b, Al (V a) (U a) := by
  classical
  by_contra hbad
  push Not at hbad
  let H : ι → Set (ℕ × ι) := fun a => {j | U a j ≠ ⊥} ∪ {j | V a j ≠ ⊥}
  have hH : ∀ d, ∃ b, ∀ a ≥ b, (H a ∩ {j | j.2 < d}).Finite := by
    intro d
    obtain ⟨b, hb⟩ := h1 d
    obtain ⟨c, hc⟩ := h2 (ind {j | j.2 < d}ᶜ)
    refine ⟨max b c, fun a ha => ?_⟩
    have hu := hb a (le_trans (le_max_left _ _) ha)
    have hv := hc a (le_trans (le_max_right _ _) ha) (hu.subset fun j hj => by
      have hj' : ¬ U a j ≤ (ind {j | j.2 < d}ᶜ : ∀ j, D j) j := hj
      constructor
      · intro h; rw [h] at hj'; exact hj' bot_le
      · by_contra h
        rw [ind_mem (show j ∈ {j : ℕ × ι | j.2 < d}ᶜ from h)] at hj'
        exact hj' le_top)
    refine (hu.union hv).subset ?_
    rintro j ⟨h | h, hd⟩
    · exact Or.inl ⟨h, hd⟩
    · right
      change ¬ V a j ≤ (ind {j | j.2 < d}ᶜ : ∀ j, D j) j
      rw [ind_not (fun h' : j ∈ {j : ℕ × ι | j.2 < d}ᶜ => h' hd)]
      exact fun h' => h (le_bot_iff.1 h')
  let G : Set (ι × Set (ℕ × ι)) := {p | ¬ Al (V p.1) (U p.1) ∧ p.2 ⊆ H p.1 ∧ (H p.1 \ p.2).Finite}
  obtain ⟨M, hM⟩ : ∃ M, Maximal
      (fun s : Set (ι × Set (ℕ × ι)) => s ⊆ G ∧ s.PairwiseDisjoint Prod.snd) M := by
    refine zorn_subset {s | s ⊆ G ∧ s.PairwiseDisjoint Prod.snd} fun c hc hch => ?_
    refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    exact (pairwiseDisjoint_sUnion hch.directedOn).2 fun s hs => (hc hs).2
  obtain ⟨⟨hMG, hMd⟩, hmax⟩ := hM
  have hVH : ∀ a j, ¬ V a j ≤ U a j → j ∈ H a := fun a j hj =>
    Or.inr fun h => hj (by rw [h]; exact bot_le)
  have bad_inf : ∀ p ∈ G, ({j | ¬ V p.1 j ≤ U p.1 j} ∩ p.2).Infinite := by
    rintro p ⟨hp, -, hc⟩ hfin
    refine hp ((hfin.union hc).subset fun j hj => ?_)
    by_cases hj2 : j ∈ p.2
    · exact Or.inl ⟨hj, hj2⟩
    · exact Or.inr ⟨hVH _ _ hj, hj2⟩
  have hunb : ∀ b, ∃ p ∈ M, b ≤ p.1 := by
    intro b
    by_contra hb
    push Not at hb
    have hinj : InjOn Prod.fst M := by
      intro p hp q hq hpq
      by_contra hne
      have hd : Disjoint p.2 q.2 := hMd hp hq hne
      refine bad_inf p (hMG hp) ((hMG hq).2.2.subset ?_)
      rintro x ⟨hx, hxp⟩
      exact ⟨hpq ▸ hVH _ _ hx, fun hxq => disjoint_left.mp hd hxp hxq⟩
    have hMc : M.Countable :=
      MapsTo.countable_of_injOn (t := Iic b) (fun p hp => (hb p hp).le) hinj (hI b)
    have hT : (⋃ p ∈ M, p.2).Countable :=
      hMc.biUnion fun p hp => ((hU p.1).union (hV p.1)).mono (hMG hp).2.1
    obtain ⟨d, hd⟩ := countable_prod_bdd hI hT
    obtain ⟨c, hc⟩ := hH d
    obtain ⟨a, hac, ha⟩ := hbad c
    let p : ι × Set (ℕ × ι) := (a, H a \ {x | x.2 < d})
    have hpG : p ∈ G := ⟨ha, diff_subset, by
      have := hc a hac
      simpa [p, diff_diff_right_self] using this⟩
    have hdisj : ∀ q ∈ M, Disjoint p.2 q.2 := fun q hq =>
      disjoint_left.mpr fun x hx hxq => hx.2 (hd x (mem_biUnion hq hxq))
    have hpM : p ∈ M := by
      refine hmax (y := insert p M) ⟨insert_subset hpG hMG, ?_⟩ (subset_insert _ _)
        (mem_insert _ _)
      exact hMd.insert fun q hq _ => hdisj q hq
    obtain ⟨x, hx⟩ := (bad_inf p hpG).nonempty
    exact disjoint_left.mp (hdisj p hpM) hx.2 hx.2
  let W : ∀ j, D j := fun j => if h : ∃ p ∈ M, j ∈ p.2 then U h.choose.1 j else ⊥
  have hW : ∀ p ∈ M, ∀ j ∈ p.2, W j = U p.1 j := by
    intro p hp j hj
    have h : ∃ p ∈ M, j ∈ p.2 := ⟨p, hp, hj⟩
    have h3 : h.choose = p := by
      by_contra hne
      exact disjoint_left.mp (hMd h.choose_spec.1 hp hne) h.choose_spec.2 hj
    have h4 : W j = U h.choose.1 j := by simp only [W, dif_pos h]
    rw [h4, h3]
  obtain ⟨b, hb⟩ := h2 W
  obtain ⟨p, hpM, hbp⟩ := hunb b
  have hUW : Al (U p.1) W := by
    refine (hMG hpM).2.2.subset fun j hj => ⟨Or.inl fun h => hj (by rw [h]; exact bot_le), ?_⟩
    intro hjp
    exact hj (hW p hpM j hjp).ge
  refine bad_inf p (hMG hpM) ((hb p.1 hbp hUW).subset ?_)
  rintro j ⟨hj, hjp⟩
  change ¬ V p.1 j ≤ W j
  rw [hW p hpM j hjp]; exact hj

/-- **Core theorem.** -/
theorem core [Uncountable ι] (hI : ∀ a : ι, (Iic a).Countable) [∀ j, Nontrivial (D j)]
    {E : ℕ → Type*} [∀ x, BooleanAlgebra (E x)] (Λ : ℕ → Type*) [∀ x, Countable (Λ x)]
    (d : ∀ x, Λ x → E x) (hd : ∀ x (b : E x), b ≠ ⊥ → ∃ l, d x l ≠ ⊥ ∧ d x l ≤ b)
    (f : (∀ j, D j) → ∀ x, E x) (hf : ∀ s t, Al (f s) (f t) ↔ Al s t)
    (hs : ∀ t, ∃ s, Al (f s) t ∧ Al t (f s)) : False := by
  classical
  choose g hg1 hg2 using hs
  have f_fin : ∀ s, Sm (f s) ↔ Sm s := by
    have h0 : Sm (f ⊥) :=
      (((hf ⊥ (g ⊥)).2 (Al.of_le fun _ => bot_le)).trans (hg1 ⊥)).sm sm_bot
    exact fun s => ⟨fun h => ((hf s ⊥).1 (Al.of_sm h _)).sm sm_bot,
      fun h => ((hf s ⊥).2 (Al.of_sm h _)).sm h0⟩
  have f_inter : ∀ s t, Sm (f s ⊓ f t) ↔ Sm (s ⊓ t) := by
    intro s t
    constructor
    · intro h
      refine (f_fin _).1 (Al.sm (Al.inf ?_ ?_) h)
      · exact (hf _ _).2 (Al.of_le fun _ => inf_le_left)
      · exact (hf _ _).2 (Al.of_le fun _ => inf_le_right)
    · intro h
      have hc : Al (g (f s ⊓ f t)) (s ⊓ t) := Al.inf
        ((hf _ _).1 ((hg1 _).trans (Al.of_le fun _ => inf_le_left)))
        ((hf _ _).1 ((hg1 _).trans (Al.of_le fun _ => inf_le_right)))
      exact (hg2 _).sm ((f_fin _).2 (hc.sm h))
  have hIici : ∀ d : ι, (Ici d).Infinite := by
    intro d h
    exact not_countable_univ (((hI d).union h.countable).mono fun x _ => le_total x d)
  let L : ℕ → Set (ℕ × ι) := fun n => {j | j.1 = n}
  let C : ι → Set (ℕ × ι) := fun a => {j | j.2 = a}
  let I : ι → Set (ℕ × ι) := fun a => {j | j.2 < a}
  -- rows
  obtain ⟨R0, hR1, hR2, hR3, hR4⟩ := trim (id : ℕ → ℕ) Function.injective_id
    (fun n => f (ind (L n))) (fun i j hij => (f_inter _ _).2 (sm_ind_inf (by
      convert finite_empty
      ext x
      simp only [L, mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun h h' => hij (h.symm.trans h'))))
  let rest : ∀ x, E x := fun x => ((Finset.range (x + 1)).sup fun m => R0 m x)ᶜ
  let R : ℕ → ∀ x, E x := fun n x => if n = x then R0 n x ⊔ rest x else R0 n x
  have hrest : ∀ n x, Disjoint (R0 n x) (rest x) := by
    intro n x
    by_cases h : R0 n x = ⊥
    · rw [h]; exact disjoint_bot_left
    · exact disjoint_compl_right.mono_left (Finset.le_sup (f := fun m => R0 m x)
        (Finset.mem_range.2 (Nat.lt_succ_of_le (hR2 n x h))))
  have hR0R : ∀ n x, R0 n x ≤ R n x := by
    intro n x
    by_cases h : n = x
    · simp only [R, if_pos h]; exact le_sup_left
    · simp only [R, if_neg h]; exact le_rfl
  have hRd : ∀ i j, i ≠ j → ∀ x, Disjoint (R i x) (R j x) := by
    intro i j hij x
    by_cases hi : i = x
    · have hj : j ≠ x := fun h => hij (hi.trans h.symm)
      simp only [R, if_pos hi, if_neg hj]
      exact Disjoint.sup_left (hR1 i j hij x) (hrest j x).symm
    · by_cases hj : j = x
      · simp only [R, if_neg hi, if_pos hj]
        exact Disjoint.sup_right (hR1 i j hij x) (hrest i x)
      · simp only [R, if_neg hi, if_neg hj]; exact hR1 i j hij x
  have hRle : ∀ n x, R n x ≠ ⊥ → n ≤ x := by
    intro n x h
    by_cases hn : n = x
    · exact hn.le
    · simp only [R, if_neg hn] at h; exact hR2 n x h
  have hRcov : ∀ x (b : E x), b ≠ ⊥ → ∃ n, b ⊓ R n x ≠ ⊥ := by
    intro x b hb
    by_contra hn
    push Not at hn
    apply hb
    have h1 : Disjoint b (rest x) := by
      have := hn x
      simp only [R, if_true] at this
      exact (disjoint_iff.2 this).mono_right le_sup_right
    have h2 : Disjoint b ((Finset.range (x + 1)).sup fun m => R0 m x) := by
      rw [Finset.disjoint_sup_right]
      exact fun m _ => (disjoint_iff.2 (hn m)).mono_right (hR0R m x)
    exact disjoint_self.1 (h2.mono_right (disjoint_compl_right_iff.1 h1))
  have hRow1 : ∀ n, Al (f (ind (L n))) (R n) := fun n => (hR4 n).trans (Al.of_le (hR0R n))
  have hRow2 : ∀ n, Al (R n) (f (ind (L n))) := by
    intro n
    refine (finite_singleton n).subset fun x hx => ?_
    by_contra hn
    have hn' : n ≠ x := fun h => hn h.symm
    apply hx
    simp only [R, if_neg hn']; exact hR3 n x
  let B : ι → ∀ x, E x := fun a => f (ind (I a))
  let Y : ι → ∀ x, E x := fun a => f (ind (C a))
  have hEB : ∀ n a, {x | ¬ R n x ≤ B a x}.Infinite := by
    intro n a h
    have h1 := al_ind ((hf _ _).1 ((hRow1 n).trans h))
    refine ((hIici a).image (f := fun b => (n, b))
      (fun x _ y _ hxy => (Prod.mk.inj hxy).2)) (h1.subset ?_)
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨rfl, not_lt.mpr hb⟩
  have hYE : ∀ n a, Sm (Y a ⊓ R n) := by
    intro n a
    refine Al.inf_sm (Al.of_le fun _ => le_rfl) (hRow2 n) ((f_inter _ _).2 (sm_ind_inf ?_))
    refine (finite_singleton (n, a)).subset ?_
    rintro ⟨m, b⟩ ⟨h1, h2⟩
    exact Prod.ext h2 h1
  have hYi : ∀ a, ¬ Sm (Y a) := by
    intro a h
    have h' : (C a).Finite := sm_ind ((f_fin _).1 h)
    refine (infinite_univ.image (f := fun n : ℕ => (n, a))
      (fun x _ y _ hxy => (Prod.mk.inj hxy).1)) (h'.subset ?_)
    rintro _ ⟨n, -, rfl⟩
    rfl
  have hcount : ∀ S : (∀ x, E x), (∀ n, Sm (S ⊓ R n)) → {j | g S j ≠ ⊥}.Countable := by
    intro S hS
    refine (countable_iUnion fun n => Finite.countable ((f_inter (g S) (ind (L n))).1
      (Al.inf_sm (hg1 S) (hRow1 n) (hS n)))).mono fun j hj => mem_iUnion.2 ⟨j.1, ?_⟩
    change g S j ⊓ (ind (L j.1) : ∀ j, D j) j ≠ ⊥
    rw [ind_mem (show j ∈ L j.1 from rfl), inf_top_eq]; exact hj
  have hbound : ∀ S : (∀ x, E x), (∀ n, Sm (S ⊓ R n)) → ∃ b, ∀ a ≥ b, Al S (B a) := by
    intro S hS
    obtain ⟨b, hb⟩ := countable_prod_bdd hI (hcount S hS)
    refine ⟨b, fun a ha => (hg2 S).trans ((hf _ _).2 (Al.of_le fun j => ?_))⟩
    by_cases h : g S j = ⊥
    · rw [h]; exact bot_le
    · rw [ind_mem (show j ∈ I a from lt_of_lt_of_le (hb j h) ha)]; exact le_top
  -- dominating functions
  have hne : ∀ a n, ∃ x, ¬ R n x ≤ B a x := fun a n => (hEB n a).nonempty
  choose u hu using hne
  have hdom : ∀ h : ℕ → ℕ, ∃ b, ∀ a ≥ b, {n | u a n ≤ h n}.Finite := by
    intro h
    let S : ∀ x, E x := fun x => (Finset.range (x + 1)).sup fun n => if x ≤ h n then R n x else ⊥
    have hSR : ∀ n x, (S ⊓ R n) x ≠ ⊥ → x ≤ h n := by
      intro n x hx
      by_contra hn
      apply hx
      change S x ⊓ R n x = ⊥
      rw [← disjoint_iff, Finset.disjoint_sup_left]
      intro m _
      by_cases hm : m = n
      · rw [hm, if_neg hn]; exact disjoint_bot_left
      · split_ifs
        · exact hRd m n hm x
        · exact disjoint_bot_left
    obtain ⟨b, hb⟩ := hbound S fun n => (finite_Iic (h n)).subset (hSR n)
    refine ⟨b, fun a ha => ((hb a ha).biUnion fun x _ => finite_Iic x).subset ?_⟩
    intro n hn
    have hn' : u a n ≤ h n := hn
    have hle : n ≤ u a n := hRle n _ fun h0 => hu a n (by rw [h0]; exact bot_le)
    refine mem_biUnion (x := u a n) ?_ hle
    intro hS
    refine hu a n (le_trans ?_ hS)
    have : (if u a n ≤ h n then R n (u a n) else ⊥) ≤ S (u a n) :=
      Finset.le_sup (f := fun m => if u a n ≤ h m then R m (u a n) else ⊥)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
    rwa [if_pos hn'] at this
  -- labels
  let Lab := Σ x, Λ x
  obtain ⟨enc, henc⟩ := exists_injective_nat Lab
  let v : Lab → ∀ x, E x := fun t => Function.update ⊥ t.1 (d t.1 t.2)
  have hv1 : ∀ t : Lab, v t t.1 = d t.1 t.2 := fun t => Function.update_self _ _ _
  have hv2 : ∀ (t : Lab) x, x ≠ t.1 → v t x = ⊥ := fun t x h => by
    simp only [v, Function.update_of_ne h]; rfl
  have hq : ∀ n a, ∃ t : Lab, v t t.1 ≠ ⊥ ∧ v t t.1 ≤ R n t.1 ∧ Disjoint (v t t.1) (B a t.1) ∧
      ∀ y, (Y a ⊓ R n) y ≠ ⊥ → u a y < t.1 := by
    intro n a
    obtain ⟨b, hb⟩ := ((hYE n a).image (u a)).bddAbove
    obtain ⟨x, hx, hbx⟩ := (hEB n a).exists_gt b
    have h0 : R n x \ B a x ≠ ⊥ := fun h => hx (sdiff_eq_bot_iff.1 h)
    obtain ⟨l, hl, hl'⟩ := hd x _ h0
    refine ⟨⟨x, l⟩, ?_, ?_, ?_, fun y hy => lt_of_le_of_lt (hb (mem_image_of_mem _ hy)) hbx⟩
    · rw [hv1]; exact hl
    · rw [hv1]; exact hl'.trans sdiff_le
    · rw [hv1]; exact disjoint_sdiff_self_left.mono_left hl'
  choose q hq1 hq2 hq3 hq4 using hq
  have row_unique : ∀ (x : ℕ) (b : E x) m n, b ≠ ⊥ → b ≤ R m x → b ≤ R n x → m = n := by
    intro x b m n hb h1 h2
    by_contra h
    exact hb (le_bot_iff.1 ((hRd m n h x) h1 h2))
  have hqle : ∀ n a, n ≤ (q n a).1 := fun n a =>
    hRle _ _ fun h => hq1 n a (le_bot_iff.1 (h ▸ hq2 n a))
  let F : Lab → Set (ℕ × ι) := fun t => {j | q j.1 j.2 = t}
  let r : Lab → ℕ := fun t => if h : ∃ j : ℕ × ι, q j.1 j.2 = t then h.choose.1 else 0
  have hr : ∀ n a, r (q n a) = n := by
    intro n a
    have h : ∃ j : ℕ × ι, q j.1 j.2 = q n a := ⟨(n, a), rfl⟩
    have h1 : r (q n a) = h.choose.1 := by simp only [r, dif_pos h]
    rw [h1]
    have h2 := hq2 h.choose.1 h.choose.2
    rw [h.choose_spec] at h2
    exact row_unique _ _ _ _ (hq1 n a) h2 (hq2 n a)
  let A : Lab → ∀ x, E x := fun t =>
    if (∃ j : ℕ × ι, q j.1 j.2 = t) then f (ind (F t)) ⊓ R (r t) else ⊥
  have hAle : ∀ t x, A t x ≤ f (ind (F t)) x := by
    intro t x
    by_cases h : ∃ j : ℕ × ι, q j.1 j.2 = t
    · simp only [A, if_pos h]; exact inf_le_left
    · simp only [A, if_neg h]; exact bot_le
  obtain ⟨G, hG1, hG2, hG3, hG4⟩ := trim enc henc A (fun i j hij =>
    Sm.mono (fun x => inf_le_inf (hAle i x) (hAle j x)) ((f_inter _ _).2 (sm_ind_inf (by
      convert finite_empty
      ext x
      simp only [F, mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun h h' => hij (h.symm.trans h')))))
  have hFG : ∀ t, (∃ j : ℕ × ι, q j.1 j.2 = t) → Al (f (ind (F t))) (G t) := by
    intro t h
    refine Al.trans ?_ (hG4 t)
    simp only [A, if_pos h]
    refine Al.inf (Al.of_le fun _ => le_rfl) (((hf _ _).2 (Al.of_le (ind_mono ?_))).trans (hRow1 _))
    rintro ⟨n, a⟩ hj
    have hj' : q n a = t := hj
    change n = r t
    rw [← hj', hr]
  have hlab : ∀ x : ℕ, {t | enc t ≤ x}.Finite := fun x => (finite_Iic x).preimage henc.injOn
  let lab : ℕ → Finset Lab := fun x => (hlab x).toFinset
  have mem_lab : ∀ t x, t ∈ lab x ↔ enc t ≤ x := fun t x => (hlab x).mem_toFinset
  let N : ∀ x, E x := fun x => ((lab x).sup fun t => G t x)ᶜ
  let pinv : (∀ x, E x) → ∀ x, E x := fun S x =>
    ((lab x).sup fun t => if v t t.1 ≤ S t.1 then G t x else ⊥) ⊔ (N x ⊓ S x)
  have hpG : ∀ S t, v t t.1 ≤ S t.1 → ∀ x, G t x ≤ pinv S x := by
    intro S t ht x
    by_cases h : G t x = ⊥
    · rw [h]; exact bot_le
    · have h1 : (if v t t.1 ≤ S t.1 then G t x else ⊥) ≤
          (lab x).sup fun t => if v t t.1 ≤ S t.1 then G t x else ⊥ :=
        Finset.le_sup (f := fun t => if v t t.1 ≤ S t.1 then G t x else ⊥)
          ((mem_lab t x).2 (hG2 t x h))
      rw [if_pos ht] at h1
      exact h1.trans le_sup_left
  have hpG' : ∀ S t x, enc t ≤ x → ¬ v t t.1 ≤ S t.1 → Disjoint (G t x) (pinv S x) := by
    intro S t x htx ht
    refine Disjoint.sup_right ?_ ?_
    · rw [Finset.disjoint_sup_right]
      intro s _
      by_cases h : v s s.1 ≤ S s.1
      · rw [if_pos h]
        exact hG1 t s (fun e => ht (e ▸ h)) x
      · rw [if_neg h]; exact disjoint_bot_right
    · exact (disjoint_compl_right.mono_left (Finset.le_sup (f := fun t => G t x)
        ((mem_lab t x).2 htx))).mono_right inf_le_left
  have hpN : ∀ S x, N x ⊓ pinv S x ≤ S x := by
    intro S x
    change N x ⊓ (_ ⊔ _) ≤ _
    rw [inf_sup_left]
    refine sup_le ?_ (inf_le_right.trans inf_le_right)
    have : Disjoint (N x) ((lab x).sup fun t => if v t t.1 ≤ S t.1 then G t x else ⊥) := by
      refine disjoint_compl_left.mono_right (Finset.sup_mono_fun fun t _ => ?_)
      split_ifs
      · exact le_rfl
      · exact bot_le
    rw [disjoint_iff.1 this]; exact bot_le
  have hfixed : ∀ S : (∀ x, E x), ∃ b, ∀ a ≥ b,
      {n | ¬ v (q n a) (q n a).1 ≤ S (q n a).1}.Finite → Al (Y a) (pinv S) := by
    intro S
    let W := g (pinv S)
    have hW : ∀ t ∈ {t : Lab | v t t.1 ≤ S t.1}, {j | j ∈ F t ∧ ¬ ⊤ ≤ W j}.Finite := by
      intro t ht
      by_cases h : ∃ j : ℕ × ι, q j.1 j.2 = t
      · refine ((hf (ind (F t)) W).1 (((hFG t h).trans (Al.of_le (hpG S t ht))).trans
          (hg2 _))).subset ?_
        rintro j ⟨hj, hj'⟩
        change ¬ _ ≤ _
        rw [ind_mem hj]; exact hj'
      · convert finite_empty
        ext j
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun hj => (h ⟨j, hj⟩).elim
    obtain ⟨b, hb⟩ := countable_prod_bdd hI
      ((to_countable {t : Lab | v t t.1 ≤ S t.1}).biUnion fun t ht => (hW t ht).countable)
    refine ⟨b, fun a ha hQ => ((hf (ind (C a)) W).2 ?_).trans (hg1 _)⟩
    refine (hQ.image fun n => (n, a)).subset ?_
    rintro ⟨n, c⟩ hj
    have hj' : ¬ (ind (C a) : ∀ j, D j) (n, c) ≤ W (n, c) := hj
    have hc : c = a := by
      by_contra h
      rw [ind_not (show (n, c) ∉ C a from h)] at hj'
      exact hj' bot_le
    subst hc
    refine ⟨n, fun hS => ?_, rfl⟩
    rw [ind_mem (show (n, c) ∈ C c from rfl)] at hj'
    exact absurd (hb (n, c) (mem_biUnion (x := q n c) hS ⟨rfl, hj'⟩)) (not_lt.mpr ha)
  -- the witnesses on the transferred side
  let h : ℕ → ℕ := fun y => max y ((lab y).sup fun t => t.1)
  have hwit : ∀ a n, (∃ y, (Y a ⊓ R n) y ≠ ⊥) → ∃ t : Lab, v t t.1 ≠ ⊥ ∧ v t t.1 ≤ R n t.1 ∧
      ∃ y, (Y a ⊓ R n) y ≠ ⊥ ∧ t.1 ≤ h y ∧ ∀ S, Y a y ≤ pinv S y → v t t.1 ≤ S t.1 := by
    rintro a n ⟨y, hy⟩
    by_cases hc : ∃ t ∈ lab y, G t y ⊓ (Y a ⊓ R n) y ≠ ⊥
    · obtain ⟨t, ht, hty⟩ := hc
      have hGt : A t y ≠ ⊥ := fun h0 => hty (by
        have h00 : G t y = ⊥ := le_bot_iff.1 ((hG3 t y).trans h0.le)
        rw [h00]; exact bot_inf_eq _)
      have hex : ∃ j : ℕ × ι, q j.1 j.2 = t := by
        by_contra hne
        exact hGt (by simp only [A, if_neg hne]; rfl)
      obtain ⟨⟨m, c⟩, hj⟩ := hex
      have hj' : q m c = t := hj
      have hrt : r t = m := by rw [← hj', hr]
      have hmn : m = n := by
        refine row_unique y _ m n hty ?_ (inf_le_right.trans inf_le_right)
        refine inf_le_left.trans ((hG3 t y).trans ?_)
        have hex : ∃ j : ℕ × ι, q j.1 j.2 = t := ⟨(m, c), hj'⟩
        simp only [A, if_pos hex, hrt]; exact inf_le_right
      subst hmn
      refine ⟨t, hj' ▸ hq1 m c, hj' ▸ hq2 m c, y, hy,
        (Finset.le_sup (f := fun t : Lab => t.1) ht).trans (le_max_right _ _), fun S hS => ?_⟩
      by_contra hn
      exact hty (le_bot_iff.1 ((hpG' S t y ((mem_lab t y).1 ht) hn) inf_le_left
        ((inf_le_right.trans inf_le_left).trans hS)))
    · push Not at hc
      have hN : (Y a ⊓ R n) y ≤ N y := by
        refine Disjoint.le_compl_left ?_
        rw [Finset.disjoint_sup_left]
        exact fun t ht => disjoint_iff.2 (hc t ht)
      obtain ⟨l, hl, hl'⟩ := hd y _ hy
      refine ⟨⟨y, l⟩, by rw [hv1]; exact hl, by rw [hv1]; exact hl'.trans inf_le_right, y, hy,
        le_max_left _ _, fun S hS => ?_⟩
      rw [hv1]
      exact (le_inf (hl'.trans hN) ((hl'.trans inf_le_left).trans hS)).trans (hpN S y)
  let NN : ι → Set ℕ := fun a => {n | ∃ y, (Y a ⊓ R n) y ≠ ⊥}
  have hNN : ∀ a, (NN a).Infinite := by
    intro a hfin
    refine hYi a ((hfin.biUnion fun n _ => hYE n a).subset fun y hy => ?_)
    obtain ⟨n, hn⟩ := hRcov y _ hy
    exact mem_biUnion (x := n) ⟨y, hn⟩ hn
  -- glueing a sequence of elements, one in each row
  let hat : (ℕ → ∀ x, E x) → ∀ x, E x := fun c x => (Finset.range (x + 1)).sup fun n => c n x
  have hat_le : ∀ c : ℕ → ∀ x, E x, (∀ n x, c n x ≤ R n x) → ∀ n x, c n x ≤ hat c x := by
    intro c hc n x
    by_cases h0 : c n x = ⊥
    · rw [h0]; exact bot_le
    · exact Finset.le_sup (f := fun n => c n x) (Finset.mem_range.2 (Nat.lt_succ_of_le
        (hRle n x fun h => h0 (le_bot_iff.1 (h ▸ hc n x)))))
  have hat_row : ∀ c : ℕ → ∀ x, E x, (∀ n x, c n x ≤ R n x) → ∀ n x, hat c x ⊓ R n x ≤ c n x := by
    intro c hc n x
    change ((Finset.range (x + 1)).sup fun n => c n x) ⊓ R n x ≤ c n x
    rw [Finset.sup_inf_distrib_right]
    refine Finset.sup_le fun m _ => ?_
    by_cases hm : m = n
    · rw [hm]; exact inf_le_left
    · rw [disjoint_iff.1 ((hRd m n hm x).mono_left (hc m x))]; exact bot_le
  have hvR : ∀ (t : Lab) n, v t t.1 ≤ R n t.1 → ∀ x, v t x ≤ R n x := by
    intro t n ht x
    by_cases hx : x = t.1
    · subst hx; exact ht
    · rw [hv2 t x hx]; exact bot_le
  have hvS : ∀ t : Lab, Sm (v t) := fun t => (finite_singleton t.1).subset fun x hx => by
    by_contra hn; exact hx (hv2 t x hn)
  let cq : ι → ℕ → ∀ x, E x := fun a n => v (q n a)
  have hcq : ∀ a n x, cq a n x ≤ R n x := fun a n => hvR _ n (hq2 n a)
  let w : ι → ℕ → Lab := fun a n => if hn : n ∈ NN a then (hwit a n hn).choose else q n a
  have hw : ∀ a n, n ∈ NN a → v (w a n) (w a n).1 ≠ ⊥ ∧ v (w a n) (w a n).1 ≤ R n (w a n).1 ∧
      ∃ y, (Y a ⊓ R n) y ≠ ⊥ ∧ (w a n).1 ≤ h y ∧
        ∀ S, Y a y ≤ pinv S y → v (w a n) (w a n).1 ≤ S (w a n).1 := by
    intro a n hn
    have : w a n = (hwit a n hn).choose := by simp only [w, dif_pos hn]
    rw [this]; exact (hwit a n hn).choose_spec
  let cr : ι → ℕ → ∀ x, E x := fun a n => if n ∈ NN a then v (w a n) else ⊥
  have hcr : ∀ a n x, cr a n x ≤ R n x := by
    intro a n x
    by_cases hn : n ∈ NN a
    · simp only [cr, if_pos hn]; exact hvR _ n (hw a n hn).2.1 x
    · simp only [cr, if_neg hn]; exact bot_le
  have hcrS : ∀ a n, Sm (cr a n) := by
    intro a n
    by_cases hn : n ∈ NN a
    · simp only [cr, if_pos hn]; exact hvS _
    · simp only [cr, if_neg hn]; exact sm_bot
  let Q : ι → ∀ x, E x := fun a => hat (cq a)
  let Z : ι → ∀ x, E x := fun a => hat (cr a)
  have gQ : ∀ s t, Al (g s) (g t) → Al s t := fun s t h =>
    ((hg2 s).trans ((hf _ _).2 h)).trans (hg1 t)
  have hYle : ∀ a n y, (Y a ⊓ R n) y ≠ ⊥ → n ≤ y := fun a n y hy =>
    hRle n y fun h0 => hy (by change _ ⊓ R n y = ⊥; rw [h0]; exact inf_bot_eq _)
  obtain ⟨b₁, hb₁⟩ := tail_separation hI (fun a => g (Q a)) (fun a => g (Z a))
    (fun a => hcount _ fun n => Sm.mono (hat_row _ (hcq a) n) (hvS _))
    (fun a => hcount _ fun n => Sm.mono (hat_row _ (hcr a) n) (hcrS a n))
    (fun b => ⟨b, fun a ha => by
      have h1 : Sm (g (Q a) ⊓ ind (I b)) := (f_inter _ _).1 (Al.inf_sm (hg1 _)
        ((hf (ind (I b)) (ind (I a))).2 (Al.of_le (ind_mono fun x hx => lt_of_lt_of_le hx ha)))
        (Sm.mono (b := ⊥) (fun x => by
          change ((Finset.range (x + 1)).sup fun n => cq a n x) ⊓ B a x ≤ ⊥
          rw [← disjoint_iff_inf_le, Finset.disjoint_sup_left]
          intro n _
          change Disjoint (v (q n a) x) _
          by_cases hx : x = (q n a).1
          · subst hx; exact hq3 n a
          · rw [hv2 _ x hx]; exact disjoint_bot_left) sm_bot))
      refine h1.subset ?_
      rintro j ⟨hj, hjb⟩
      change g (Q a) j ⊓ (ind (I b) : ∀ j, D j) j ≠ ⊥
      rw [ind_mem (show j ∈ I b from hjb), inf_top_eq]; exact hj⟩)
    (fun W => by
      obtain ⟨b, hb⟩ := hfixed (f W)
      refine ⟨b, fun a ha hUW => (hf _ _).1 ((hg1 _).trans ?_)⟩
      have h1 : Al (Q a) (f W) := (hg2 _).trans ((hf _ _).2 hUW)
      have h2 : Al (Y a) (pinv (f W)) := by
        refine hb a ha ((h1.biUnion fun x _ => finite_Iic x).subset fun n hn => ?_)
        exact mem_biUnion (x := (q n a).1)
          (fun hle => hn ((hat_le _ (hcq a) n (q n a).1).trans hle)) (hqle n a)
      have h3 : {n | n ∈ NN a ∧ ¬ v (w a n) (w a n).1 ≤ f W (w a n).1}.Finite := by
        refine (h2.biUnion fun y _ => finite_Iic y).subset ?_
        rintro n ⟨hn, hbad⟩
        obtain ⟨-, -, y, hy, -, hS⟩ := hw a n hn
        exact mem_biUnion (x := y) (fun hle => hbad (hS _ hle)) (hYle a n y hy)
      refine (h3.biUnion fun n _ => hvS (w a n)).subset fun x hx => ?_
      by_contra hn
      apply hx
      refine Finset.sup_le fun n _ => ?_
      by_cases hnN : n ∈ NN a
      · simp only [cr, if_pos hnN]
        by_cases hvx : v (w a n) x = ⊥
        · rw [hvx]; exact bot_le
        · have hx1 : x = (w a n).1 := by
            by_contra h'; exact hvx (hv2 _ _ h')
          by_contra hle
          refine hn (mem_biUnion (x := n) ⟨hnN, ?_⟩ hvx)
          intro h'; apply hle; rw [hx1]; exact h'
      · simp only [cr, if_neg hnN]; exact bot_le)
  obtain ⟨b₂, hb₂⟩ := hdom h
  let a := max b₁ b₂
  have hZQ : Al (Z a) (Q a) := gQ _ _ (hb₁ a (le_max_left _ _))
  refine hNN a (((hZQ.biUnion fun x _ => finite_Iic x).union
    ((hb₂ a (le_max_right _ _)).biUnion fun y _ => finite_Iic y)).subset fun n hn => ?_)
  obtain ⟨h1, h2, y, hy, hyh, -⟩ := hw a n hn
  by_cases hle : Z a (w a n).1 ≤ Q a (w a n).1
  · right
    refine mem_biUnion (x := y) ?_ (hYle a n y hy)
    have h3 : v (w a n) (w a n).1 ≤ Z a (w a n).1 := by
      have := hat_le _ (hcr a) n (w a n).1
      simp only [cr, if_pos hn] at this
      exact this
    have h4 : v (w a n) (w a n).1 ≤ v (q n a) (w a n).1 :=
      (le_inf (h3.trans hle) h2).trans (hat_row _ (hcq a) n _)
    have h5 : (w a n).1 = (q n a).1 := by
      by_contra h'
      rw [hv2 _ _ h'] at h4
      exact h1 (le_bot_iff.1 h4)
    exact ((hq4 n a y hy).trans_le (h5 ▸ hyh)).le
  · left
    exact mem_biUnion (x := (w a n).1) hle
      (hRle n _ fun h0 => h1 (le_bot_iff.1 (h0 ▸ h2)))

end order

/-- **Theorem.** For nontrivial `D j`, `#J = ℵ₁`, and Boolean algebras `E x`, `x : ℕ`, with countable
dense sets, the reduced products over the finite ideal are not isomorphic. -/
theorem not_iso {J : Type} (hJ : Cardinal.mk J = Cardinal.aleph 1) {D : J → Type}
    [∀ j, BooleanAlgebra (D j)] [∀ j, Nontrivial (D j)]
    {E : ℕ → Type} [∀ x, BooleanAlgebra (E x)] (Λ : ℕ → Type) [∀ x, Countable (Λ x)]
    (d : ∀ x, Λ x → E x) (hd : ∀ x (b : E x), b ≠ ⊥ → ∃ l, d x l ≠ ⊥ ∧ d x l ≤ b) :
    ¬ ∃ f : (∀ j, D j) → ∀ x, E x, (∀ s t, Al (f s) (f t) ↔ Al s t) ∧
      ∀ t, ∃ s, Al (f s) t ∧ Al t (f s) := by
  rintro ⟨f, hf, hs⟩
  let ι := (Cardinal.aleph 1).ord.ToType
  have hι : Cardinal.mk ι = Cardinal.aleph 1 := Cardinal.mk_ord_toType _
  have : Uncountable ι := by
    rw [← Cardinal.aleph0_lt_mk_iff, hι]; exact Cardinal.aleph0_lt_aleph_one
  have hI : ∀ a : ι, (Iic a).Countable := by
    intro a
    have h1 : (Iio a).Countable := by
      rw [← Cardinal.le_aleph0_iff_set_countable, ← Cardinal.lt_aleph_one_iff]
      simpa [ι] using Cardinal.mk_Iio_lt a
    rw [← Iio_union_right]
    exact h1.union (countable_singleton a)
  obtain ⟨φ⟩ : Nonempty ((ℕ × ι) ≃ J) := by
    rw [← Cardinal.eq, Cardinal.mk_prod, hJ, hι]
    simp [Cardinal.aleph0_mul_eq, Cardinal.aleph0_le_aleph]
  let ψ : (∀ i, D (φ i)) ≃ ∀ j, D j := Equiv.piCongrLeft D φ
  have hψ : ∀ s i, ψ s (φ i) = s i := fun s i => Equiv.piCongrLeft_apply_apply D φ s i
  have hal : ∀ s t, Al (ψ s) (ψ t) ↔ Al s t := by
    intro s t
    unfold Al
    rw [← Set.finite_image_iff φ.injective.injOn]
    have : (φ '' {i | ¬ s i ≤ t i}) = {j | ¬ ψ s j ≤ ψ t j} := by
      ext j
      obtain ⟨i, rfl⟩ := φ.surjective j
      simp [hψ]
    rw [this]
  refine core hI Λ d hd (D := fun i => D (φ i)) (fun s => f (ψ s))
    (fun s t => (hf _ _).trans (hal s t)) fun t => ?_
  obtain ⟨s, hs1⟩ := hs t
  exact ⟨ψ.symm s, by simpa using hs1⟩

end KatowiceBA

#print axioms KatowiceBA.not_iso
