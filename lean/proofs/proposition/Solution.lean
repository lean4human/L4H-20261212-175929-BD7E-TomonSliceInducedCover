import Target

private theorem block_parent {m j x : ℕ} :
    x / m ^ j / m = x / m ^ (j + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

private theorem block_convex {m x y z b : ℕ}
    (hxy : x ≤ y) (hyz : y ≤ z) (hx : x / m = b) (hz : z / m = b) :
    y / m = b := by
  apply le_antisymm
  · simpa [hz] using Nat.div_le_div_right hyz (c := m)
  · simpa [hx] using Nat.div_le_div_right hxy (c := m)

private theorem rank_div {m q r : ℕ} (hm : 0 < m) (hr : r < m) :
    (m * q + r) / m = q := by
  rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hr, Nat.add_zero]

private theorem noise_lt {m : ℕ} (label : Fin m → Bool) (i : Fin m) :
    TomonNoiseRank label i < m := by
  classical
  have hh : ((Finset.univ : Finset (Fin m)).filter fun a =>
      (label a = false ∧ label i = true) ∨ (label a = label i ∧ i < a)) ⊂ Finset.univ := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have hi := Finset.mem_univ i
    rw [← heq] at hi
    simp at hi
  simpa [TomonNoiseRank] using Finset.card_lt_card hh

private theorem position_count_lt {n : ℕ} {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ S) : (S.filter (· < i)).card < S.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  rw [← heq] at hi
  simp at hi

private theorem position_count_strict {n : ℕ} {S : Finset (Fin n)} {i l : Fin n}
    (hi : i ∈ S) (hil : i < l) : (S.filter (· < i)).card < (S.filter (· < l)).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, ha.2.trans hil⟩
  · intro heq
    have hp : i ∈ S.filter (· < l) := Finset.mem_filter.mpr ⟨hi, hil⟩
    rw [← heq] at hp
    simp at hp

private def noise_score {m : ℕ} (label : Fin m → Bool) (i : Fin m) : ℕ :=
  (if label i then m else 0) + (m - 1 - i.val)

private theorem noise_score_lt {m : ℕ} (label : Fin m → Bool) (a b : Fin m) :
    noise_score label a < noise_score label b ↔
      (label a = false ∧ label b = true) ∨ (label a = label b ∧ b < a) := by
  have ha := a.isLt
  have hb := b.isLt
  cases hla : label a <;> cases hlb : label b <;>
    simp [noise_score, hla, hlb] <;> omega

private theorem noise_score_inj {m : ℕ} (label : Fin m → Bool) :
    Function.Injective (noise_score label) := by
  intro a b heq
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  cases hla : label a <;> cases hlb : label b <;>
    simp [noise_score, hla, hlb] at heq <;> omega

private theorem noise_inj {m : ℕ} (label : Fin m → Bool) :
    Function.Injective (TomonNoiseRank label) := by
  classical
  intro a b h
  apply noise_score_inj label
  suffices strict : ∀ i j, noise_score label i < noise_score label j →
      TomonNoiseRank label i < TomonNoiseRank label j by
    rcases lt_trichotomy (noise_score label a) (noise_score label b) with lt | eq | gt
    · exact False.elim ((strict a b lt).ne h)
    · exact eq
    · exact False.elim ((strict b a gt).ne h.symm)
  intro i j hij
  unfold TomonNoiseRank
  simp_rw [← noise_score_lt]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.trans hij
  · intro heq
    have hi : i ∈ Finset.univ.filter (fun a => noise_score label a < noise_score label j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩
    rw [← heq] at hi
    simp at hi

private def slice_points {m k : ℕ} (seed : TomonSample m k) (j block tag : ℕ) :
    Finset (Fin (m ^ k)) :=
  Finset.univ.filter fun x =>
    x.val / m ^ (j + 1) = block ∧ TomonSlicePermutation m k seed j x = tag

private theorem slice_points_card {m k : ℕ} (hm : 0 < m) (seed : TomonSample m k)
    (j block tag : ℕ)
    (injective_in_block : ∀ a b : Fin (m ^ k), a.val / m ^ j = b.val / m ^ j →
      TomonSlicePermutation m k seed j a = TomonSlicePermutation m k seed j b → a = b) :
    (slice_points seed j block tag).card ≤ m := by
  let digit (x : Fin (m ^ k)) : Fin m := ⟨x.val / m ^ j % m, Nat.mod_lt _ hm⟩
  have bound := Finset.card_le_card_of_injOn digit
    (t := (Finset.univ : Finset (Fin m))) (s := slice_points seed j block tag)
    (fun _ _ => Finset.mem_univ _) ?_
  · simpa using bound
  · intro a ha b hb hab
    simp only [Finset.mem_coe, slice_points, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    apply injective_in_block
    · have hdigit := congrArg Fin.val hab
      change a.val / m ^ j % m = b.val / m ^ j % m at hdigit
      have hparent : a.val / m ^ j / m = b.val / m ^ j / m := by
        rw [block_parent, block_parent, ha.1, hb.1]
      have ea := Nat.mod_add_div (a.val / m ^ j) m
      have eb := Nat.mod_add_div (b.val / m ^ j) m
      rw [hdigit, hparent] at ea
      exact ea.symm.trans eb
    · exact ha.2.trans hb.2.symm

private theorem step_equation {m k : ℕ} (hm : 0 < m) (seed : TomonSample m k)
    (j : ℕ) (hj : j < k)
    (bounded : ∀ a, TomonSlicePermutation m k seed j a < m ^ j)
    (injective_in_block : ∀ a b : Fin (m ^ k), a.val / m ^ j = b.val / m ^ j →
      TomonSlicePermutation m k seed j a = TomonSlicePermutation m k seed j b → a = b)
    (a : Fin (m ^ k)) :
    let block := a.val / m ^ (j + 1)
    let tag := TomonSlicePermutation m k seed j a
    ∃ (hs : block * m ^ j + tag < m ^ k / m)
      (hi : ((slice_points seed j block tag).filter (· < a)).card < m),
      TomonSlicePermutation m k seed (j + 1) a =
        m * tag + TomonNoiseRank (seed ⟨j, hj⟩ ⟨block * m ^ j + tag, hs⟩)
          ⟨((slice_points seed j block tag).filter (· < a)).card, hi⟩ := by
  dsimp only
  let block := a.val / m ^ (j + 1)
  let tag := TomonSlicePermutation m k seed j a
  change ∃ (hs : block * m ^ j + tag < m ^ k / m)
      (hi : ((slice_points seed j block tag).filter (· < a)).card < m), _
  have hp : 0 < m ^ (j + 1) := pow_pos hm _
  have hb : block < m ^ (k - (j + 1)) := by
    dsimp [block]
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [← pow_add, Nat.sub_add_cancel (by omega : j + 1 ≤ k)]
    exact a.isLt
  have hs : block * m ^ j + tag < m ^ k / m := by
    have hk : k = (k - (j + 1) + j) + 1 := by omega
    have heq : m ^ k / m = m ^ (k - (j + 1)) * m ^ j := by
      calc
        m ^ k / m = m ^ (k - (j + 1) + j + 1) / m :=
          congrArg (fun t => m ^ t / m) hk
        _ = m ^ (k - (j + 1) + j) := by
          rw [pow_succ, Nat.mul_comm (m ^ _) m]
          simpa using rank_div (q := m ^ (k - (j + 1) + j)) (r := 0) hm hm
        _ = _ := pow_add _ _ _
    rw [heq]
    have hmul := Nat.mul_le_mul_right (m ^ j) (Nat.succ_le_of_lt hb)
    rw [Nat.succ_mul] at hmul
    have htag : tag < m ^ j := bounded a
    omega
  have ha : a ∈ slice_points seed j block tag := by simp [slice_points, block, tag]
  have hi : ((slice_points seed j block tag).filter (· < a)).card < m :=
    (position_count_lt ha).trans_le (slice_points_card hm seed j block tag injective_in_block)
  refine ⟨hs, hi, ?_⟩
  have hcount : ((Finset.univ : Finset (Fin (m ^ k))).filter fun x =>
      x < a ∧ x.val / m ^ (j + 1) = block ∧ TomonSlicePermutation m k seed j x = tag) =
      (slice_points seed j block tag).filter (· < a) := by
    ext x
    simp [slice_points, and_left_comm, and_comm]
  let count := ((Finset.univ : Finset (Fin (m ^ k))).filter fun x =>
      x < a ∧ x.val / m ^ (j + 1) = block ∧ TomonSlicePermutation m k seed j x = tag).card
  have hcountEq : count = ((slice_points seed j block tag).filter (· < a)).card :=
    congrArg Finset.card hcount
  have hcountLt : count < m := hcountEq ▸ hi
  change (if hLevel : j < k then
      if hSlice : block * m ^ j + tag < m ^ k / m then
        if hIndex : count < m then
          m * tag + TomonNoiseRank (seed ⟨j, hLevel⟩ ⟨block * m ^ j + tag, hSlice⟩)
            ⟨count, hIndex⟩
        else 0
      else 0
    else 0) = _
  rw [dite_eq_left hj, dite_eq_left hs, dite_eq_left hcountLt]
  congr 2
  exact Fin.ext hcountEq

private theorem permutation_invariants {m k : ℕ} (hm : 0 < m) (seed : TomonSample m k)
    (j : ℕ) (hj : j ≤ k) :
    (∀ a, TomonSlicePermutation m k seed j a < m ^ j) ∧
    (∀ a b : Fin (m ^ k), a.val / m ^ j = b.val / m ^ j →
      TomonSlicePermutation m k seed j a = TomonSlicePermutation m k seed j b → a = b) ∧
    (∀ a, 0 < j → TomonSlicePermutation m k seed j a / m =
      TomonSlicePermutation m k seed (j - 1) a) := by
  induction j with
  | zero =>
    refine ⟨fun a => ?_, ?_, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    · simp [TomonSlicePermutation]
    · intro a b hab _
      exact Fin.ext (by simpa using hab)
  | succ j ih =>
    obtain ⟨bound, inj, _⟩ := ih (by omega)
    have hjk : j < k := by omega
    have digit (a : Fin (m ^ k)) :
        ∃ r < m, TomonSlicePermutation m k seed (j + 1) a =
          m * TomonSlicePermutation m k seed j a + r := by
      obtain ⟨hs, hi, eq⟩ := step_equation hm seed j hjk bound inj a
      exact ⟨_, noise_lt _ _, eq⟩
    have div_rank (a : Fin (m ^ k)) :
        TomonSlicePermutation m k seed (j + 1) a / m =
          TomonSlicePermutation m k seed j a := by
      obtain ⟨r, hr, heq⟩ := digit a
      rw [heq, rank_div hm hr]
    refine ⟨?_, ?_, fun a _ => div_rank a⟩
    · intro a
      obtain ⟨r, hr, heq⟩ := digit a
      rw [heq, pow_succ, Nat.mul_comm (m ^ j) m]
      have h := Nat.mul_le_mul_left m (Nat.succ_le_of_lt (bound a))
      rw [Nat.mul_succ] at h
      omega
    · intro a b hblock hval
      have htag : TomonSlicePermutation m k seed j a = TomonSlicePermutation m k seed j b := by
        rw [← div_rank a, ← div_rank b, hval]
      obtain ⟨ha, hia, ea⟩ := step_equation hm seed j hjk bound inj a
      obtain ⟨hb, hib, eb⟩ := step_equation hm seed j hjk bound inj b
      rw [ea, eb] at hval
      have hfactor := congrArg (fun tag => m * tag) htag
      have hseed : (⟨a.val / m ^ (j + 1) * m ^ j + TomonSlicePermutation m k seed j a, ha⟩ :
          Fin (m ^ k / m)) = ⟨b.val / m ^ (j + 1) * m ^ j + TomonSlicePermutation m k seed j b, hb⟩ := by
        apply Fin.ext
        dsimp only
        rw [hblock, htag]
      simp only [hseed, hfactor, Nat.add_left_cancel_iff] at hval
      have hidx := congrArg Fin.val (noise_inj _ hval)
      change ((slice_points seed j (a.val / m ^ (j + 1))
          (TomonSlicePermutation m k seed j a)).filter (· < a)).card =
        ((slice_points seed j (b.val / m ^ (j + 1))
          (TomonSlicePermutation m k seed j b)).filter (· < b)).card at hidx
      rw [hblock, htag] at hidx
      let S := slice_points seed j (b.val / m ^ (j + 1)) (TomonSlicePermutation m k seed j b)
      have a_mem : a ∈ S := by simp [S, slice_points, hblock, htag]
      have b_mem : b ∈ S := by simp [S, slice_points]
      rcases lt_trichotomy a b with hab | eq | hba
      · exact False.elim ((position_count_strict a_mem hab).ne hidx)
      · exact eq
      · exact False.elim ((position_count_strict b_mem hba).ne hidx.symm)

private theorem rank_projection {m k : ℕ} (hm : 0 < m) (seed : TomonSample m k)
    {j l : ℕ} (hjl : j ≤ l) (hlk : l ≤ k) (a : Fin (m ^ k)) :
    TomonSlicePermutation m k seed l a / m ^ (l - j) =
      TomonSlicePermutation m k seed j a := by
  induction l, hjl using Nat.le_induction with
  | base => simp
  | succ l hle ih =>
    have div_rank := (permutation_invariants hm seed (l + 1) hlk).2.2 a (by omega)
    rw [show l + 1 - j = (l - j) + 1 by omega, pow_succ',
      ← Nat.div_div_eq_div_mul, div_rank]
    exact ih (by omega)

private theorem rank_order_in_block {m k j : ℕ} (hm : 0 < m) (seed : TomonSample m k)
    (hj : j ≤ k) {a b : Fin (m ^ k)} (hab : a ≠ b)
    (hblock : a.val / m ^ j = b.val / m ^ j) :
    TomonSlicePermutation m k seed k a < TomonSlicePermutation m k seed k b ↔
      TomonSlicePermutation m k seed j a < TomonSlicePermutation m k seed j b := by
  have ha := rank_projection hm seed hj (le_refl k) a
  have hb := rank_projection hm seed hj (le_refl k) b
  constructor
  · intro h
    have weak := Nat.div_le_div_right h.le (c := m ^ (k - j))
    rw [ha, hb] at weak
    exact lt_of_le_of_ne weak (fun heq => hab ((permutation_invariants hm seed j hj).2.1 a b hblock heq))
  · intro h
    by_contra! hrev
    have weak := Nat.div_le_div_right hrev (c := m ^ (k - j))
    rw [ha, hb] at weak
    exact h.not_ge weak

private theorem symmetric_slice_cover {m k j block tag : ℕ}
    (hm : 0 < m) (seed : TomonSample m k) (hj : j ≤ k) (h0 : 0 < j)
    {i l : Fin (m ^ k)}
    (hi : i.val / m ^ j = block ∧ TomonSlicePermutation m k seed (j - 1) i = tag)
    (hl : l.val / m ^ j = block ∧ TomonSlicePermutation m k seed (j - 1) l = tag) :
    TomonPermutationCover (TomonSlicePermutation m k seed k) i l ↔
      TomonSliceCover (TomonSlicePermutation m k seed j)
        (fun a => a.val / m ^ j = block ∧ TomonSlicePermutation m k seed (j - 1) a = tag) i l := by
  have local_div (a : Fin (m ^ k)) := (permutation_invariants hm seed j hj).2.2 a h0
  have rank_between (a : Fin (m ^ k)) (hia : i < a) (hal : a < l) :
      a.val / m ^ j = block ∧
      ((TomonSlicePermutation m k seed k i < TomonSlicePermutation m k seed k a ∧
        TomonSlicePermutation m k seed k a < TomonSlicePermutation m k seed k l) ↔
       (TomonSlicePermutation m k seed j i < TomonSlicePermutation m k seed j a ∧
        TomonSlicePermutation m k seed j a < TomonSlicePermutation m k seed j l)) := by
    have hblock := block_convex (show i.val ≤ a.val from hia.le) (show a.val ≤ l.val from hal.le) hi.1 hl.1
    exact ⟨hblock, and_congr
      (rank_order_in_block hm seed hj hia.ne (hi.1.trans hblock.symm))
      (rank_order_in_block hm seed hj hal.ne (hblock.trans hl.1.symm))⟩
  constructor
  · rintro ⟨hil, hval, hcover⟩
    refine ⟨hil, (rank_order_in_block hm seed hj hil.ne (hi.1.trans hl.1.symm)).mp hval, ?_⟩
    intro a _ hia hal hlocal
    exact hcover a hia hal ((rank_between a hia hal).2.mpr hlocal)
  · rintro ⟨hil, hval, hcover⟩
    refine ⟨hil, (rank_order_in_block hm seed hj hil.ne (hi.1.trans hl.1.symm)).mpr hval, ?_⟩
    intro a hia hal hfinal
    obtain ⟨hblock, equiv⟩ := rank_between a hia hal
    have hlocal := equiv.mp hfinal
    have htag := block_convex hlocal.1.le hlocal.2.le
      ((local_div i).trans hi.2) ((local_div l).trans hl.2)
    exact hcover a ⟨hblock, (local_div a).symm.trans htag⟩ hia hal hlocal

theorem wishpool_solution : wishpool_target_prop := by
  intro k _ _
  dsimp only
  intro seed j h0 hj block tag _ _ i l hi hl
  have hm : 0 < (2 : ℕ) ^ (k / 2) := by positivity
  unfold TomonPermutationAdjacent
  exact or_congr
    (symmetric_slice_cover hm seed hj h0 hi hl)
    (symmetric_slice_cover hm seed hj h0 hl hi)
