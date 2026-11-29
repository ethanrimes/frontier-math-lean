import FrontierMath.OeisA397524Blocks
import FrontierMath.OeisA397524Expansion
import FrontierMath.OeisA397524Infinite

namespace FrontierMath.OeisA397524

private structure Certificate where
  topTerm : Monomial
  (q top carry : Nat)
  blocks : List Block

private def Certificate.valid (c : Certificate) : Prop :=
  validBlocks c.q c.carry c.topTerm c.blocks ∧
  c.topTerm.2.2.2 = (c.q : Int)*c.top + c.carry ∧
  (basePosition (firstTerm c.topTerm c.blocks).1 (firstTerm c.topTerm c.blocks).2.1
    (firstTerm c.topTerm c.blocks).2.2.1 = 0 ∧
   ratePosition (firstTerm c.topTerm c.blocks).1 (firstTerm c.topTerm c.blocks).2.1
    (firstTerm c.topTerm c.blocks).2.2.1 = 0) ∧
  firstCarry c.carry c.blocks = 0

private instance (c : Certificate) : Decidable c.valid := by
  unfold Certificate.valid
  infer_instance

private def Certificate.quotient (c : Certificate) (u : Nat) : Nat :=
  quotientValue c.top u c.blocks

def highPower (u : Nat) : Int := 10^(11820+2088*u)
def middlePower (u : Nat) : Int := 10^(1278+225*u)
def lowPower (u : Nat) : Int := 10^(841+144*u)

private theorem monomial_power (i j k a b c : Nat) :
    (10 : Int)^(a*i+b*j+c*k) = ((10 : Int)^a)^i * ((10 : Int)^b)^j * ((10 : Int)^c)^k := by
  simp only [pow_add, pow_mul]

private theorem atPosition_eq (term : Monomial) (u : Nat) :
    atPosition term u = monomialValue (highPower u) (middlePower u) (lowPower u) term := by
  obtain ⟨i,j,k,c⟩ := term
  have h : position (i,j,k,c) u = (11820+2088*u)*i + (1278+225*u)*j + (841+144*u)*k := by
    simp only [position, basePosition, ratePosition]
    ring
  rw [atPosition, h, monomial_power]
  simp only [monomialValue, highPower, middlePower, lowPower]
  ac_rfl

private theorem Certificate.quotient_eq (c : Certificate) (h : c.valid) (u : Nat) :
    (c.q : Int)*c.quotient u =
      ((allTerms c.topTerm c.blocks).map
        (monomialValue (highPower u) (middlePower u) (lowPower u))).sum := by
  obtain ⟨hBlocks,hTop,hPos,hCarry⟩ := h
  have he := raw_eq_quotient (top := c.top) hBlocks hTop u
  rw [hCarry, Nat.cast_zero, add_zero] at he
  rw [Certificate.quotient, ← he, first_position_zero hBlocks hPos u]
  simp only [atPosition_eq]

private theorem Certificate.quotient_digitSum (c : Certificate) (h : c.valid) (u : Nat)
    (hBase : evalDigits c.top 0 c.blocks = 158167) (hGrowth : digitGrowth c.blocks = 27945) :
    decimalDigitSum (c.quotient u) = 158167 + 27945*u := by
  rw [Certificate.quotient, quotient_digits h.1, hBase, hGrowth]

private def certOne : Certificate where
  topTerm := (1, 0, 0, 94)
  q := 3
  top := 31
  carry := 1
  blocks := [
    ⟨(0, 0, 0, -855), 3, 0, 31, 90, 16, 999999999, 9999999999999999999999999999715⟩,
    ⟨(0, 0, 1, -1389), 3, 3, 32, 45, 9, 999999999, 99999999999999999999999999999536⟩,
    ⟨(0, 1, 0, -1951), 1, 3, 30, 1168, 207, 333333333, 333333333333333333333333332682⟩]

private theorem certOneValid : certOne.valid := by decide

private theorem certOneTerms : allTerms certOne.topTerm certOne.blocks =
    powerOneTerms := by decide

private def certTwo : Certificate where
  topTerm := (2, 0, 0, 8836)
  q := 9
  top := 981
  carry := 7
  blocks := [
    ⟨(0, 0, 0, 731025), 0, 0, 31, 90, 16, 0, 81225⟩,
    ⟨(0, 0, 1, 2375190), 0, 0, 32, 45, 9, 0, 263910⟩,
    ⟨(0, 1, 0, 3336210), 0, 0, 35, 41, 7, 0, 370690⟩,
    ⟨(0, 0, 2, 1929321), 0, 0, 32, 45, 9, 0, 214369⟩,
    ⟨(0, 1, 1, 5419878), 3, 0, 32, 45, 9, 333333333, 33333333333333333333333333935542⟩,
    ⟨(0, 2, 0, 3806401), 8, 3, 30, 1026, 182, 888888888, 888888888888888888888889311822⟩,
    ⟨(1, 0, 0, -160740), 8, 8, 31, 90, 16, 888888888, 8888888888888888888888888871028⟩,
    ⟨(1, 0, 1, -261132), 5, 8, 32, 45, 9, 555555555, 55555555555555555555555555526540⟩,
    ⟨(1, 1, 0, -366788), 7, 5, 30, 1168, 207, 777777777, 777777777777777777777777737023⟩]

private theorem certTwoValid : certTwo.valid := by decide

private theorem certTwoTerms : allTerms certTwo.topTerm certTwo.blocks =
    powerTwoTerms := by decide

private def certThree : Certificate where
  topTerm := (3, 0, 0, 830584)
  q := 27
  top := 30762
  carry := 10
  blocks := [
    ⟨(0, 0, 0, -625026375), 27, 0, 31, 90, 16, 999999999, 9999999999999999999999976850875⟩,
    ⟨(0, 0, 1, -3046181175), 27, 27, 32, 45, 9, 999999999, 99999999999999999999999887178474⟩,
    ⟨(0, 1, 0, -4278689325), 27, 27, 35, 41, 7, 999999999, 99999999999999999999999999841530024⟩,
    ⟨(0, 0, 2, -4948708365), 27, 27, 32, 45, 9, 999999999, 99999999999999999999999816714504⟩,
    ⟨(0, 1, 1, -13901987070), 27, 27, 35, 41, 7, 999999999, 99999999999999999999999999485111589⟩,
    ⟨(0, 0, 3, -2679826869), 27, 27, 33, 0, 2, 999999999, 999999999999999999999999900747152⟩,
    ⟨(0, 2, 0, -9763418565), 27, 27, 35, 41, 7, 999999999, 99999999999999999999999999638391904⟩,
    ⟨(0, 1, 2, -11292315813), 27, 27, 32, 45, 9, 999999999, 99999999999999999999999581766080⟩,
    ⟨(0, 2, 1, -15861272967), 9, 27, 32, 45, 9, 333333333, 33333333333333333333332745878778⟩,
    ⟨(0, 3, 0, -7426288351), 1, 9, 30, 884, 157, 37037037, 37037037037037037036761989320⟩,
    ⟨(1, 0, 0, 206149050), 19, 1, 31, 90, 16, 703703703, 7037037037037037037037044672187⟩,
    ⟨(1, 0, 1, 669803580), 1, 19, 32, 45, 9, 37037037, 3703703703703703703703728511243⟩,
    ⟨(1, 1, 0, 940811220), 10, 1, 35, 41, 7, 370370370, 37037037037037037037037037071881897⟩,
    ⟨(1, 0, 2, 544068522), 19, 10, 32, 45, 9, 703703703, 70370370370370370370370390521056⟩,
    ⟨(1, 1, 1, 1528405596), 10, 19, 32, 45, 9, 370370370, 37037037037037037037037093644651⟩,
    ⟨(1, 2, 0, 1073405082), 16, 10, 30, 1026, 182, 592592592, 592592592592592592592632348336⟩,
    ⟨(2, 0, 0, -22664340), 7, 16, 31, 90, 16, 259259259, 2592592592592592592592591753172⟩,
    ⟨(2, 0, 1, -36819612), 25, 7, 32, 45, 9, 925925925, 92592592592592592592592591228903⟩,
    ⟨(2, 1, 0, -51717108), 10, 25, 30, 1168, 207, 370370370, 370370370370370370370368454921⟩]

private theorem certThreeValid : certThree.valid := by decide

private theorem certThreeTerms : allTerms certThree.topTerm certThree.blocks =
    powerThreeTerms := by decide

private def certFour : Certificate where
  topTerm := (4, 0, 0, 78074896)
  q := 81
  top := 963887
  carry := 49
  blocks := [
    ⟨(0, 0, 0, 534397550625), 0, 0, 31, 90, 16, 0, 6597500625⟩,
    ⟨(0, 0, 1, 3472646539500), 0, 0, 32, 45, 9, 0, 42872179500⟩,
    ⟨(0, 1, 0, 4877705830500), 0, 0, 35, 41, 7, 0, 60218590500⟩,
    ⟨(0, 0, 2, 8462291304150), 0, 0, 32, 45, 9, 0, 104472732150⟩,
    ⟨(0, 1, 1, 23772397889700), 0, 0, 35, 41, 7, 0, 293486393700⟩,
    ⟨(0, 0, 3, 9165007891980), 0, 0, 33, 0, 2, 0, 113148245580⟩,
    ⟨(0, 2, 0, 16695445746150), 0, 0, 35, 41, 7, 0, 206116614150⟩,
    ⟨(0, 1, 2, 38619720080460), 0, 0, 35, 41, 7, 0, 476786667660⟩,
    ⟨(0, 0, 4, 3722279521041), 0, 0, 33, 0, 2, 0, 45954068161⟩,
    ⟨(0, 2, 1, 54245553547140), 0, 0, 35, 41, 7, 0, 669698191940⟩,
    ⟨(0, 1, 3, 20913368885676), 54, 0, 33, 0, 2, 666666666, 666666666666666666666924856405996⟩,
    ⟨(0, 3, 0, 25397906160420), 36, 54, 35, 41, 7, 444444444, 44444444444444444444444757998841486⟩,
    ⟨(0, 2, 2, 44062616302326), 63, 36, 32, 45, 9, 777777777, 77777777777777777778321760695090⟩,
    ⟨(0, 3, 1, 41260458078156), 15, 63, 32, 45, 9, 185185185, 18518518518518518519027906889853⟩,
    ⟨(0, 4, 0, 14488688572801), 71, 15, 30, 742, 132, 876543209, 876543209876543210055415908306⟩,
    ⟨(1, 0, 0, -235009917000), 26, 71, 31, 90, 16, 320987654, 3209876543209876543206975186209⟩,
    ⟨(1, 0, 1, -1145364121800), 71, 26, 32, 45, 9, 876543209, 87654320987654320987640180689854⟩,
    ⟨(1, 1, 0, -1608787186200), 62, 71, 35, 41, 7, 765432098, 76543209876543209876543190014973009⟩,
    ⟨(1, 0, 2, -1860714345240), 26, 62, 32, 45, 9, 320987654, 32098765432098765432075793650058⟩,
    ⟨(1, 1, 1, -5227147138320), 17, 26, 35, 41, 7, 209876543, 20987654320987654320987589788306934⟩,
    ⟨(1, 0, 3, -1007614902744), 17, 17, 33, 0, 2, 209876543, 209876543209876543209864103519719⟩,
    ⟨(1, 2, 0, -3671045380440), 62, 17, 35, 41, 7, 765432098, 76543209876543209876543164554995303⟩,
    ⟨(1, 1, 2, -4245910745688), 53, 62, 32, 45, 9, 654320987, 65432098765432098765379680114250⟩,
    ⟨(1, 2, 1, -5963838635592), 53, 53, 32, 45, 9, 654320987, 65432098765432098765358471127955⟩,
    ⟨(1, 3, 0, -2792284419976), 69, 53, 30, 884, 157, 851851851, 851851851851851851817379204691⟩,
    ⟨(2, 0, 0, 38756021400), 15, 69, 31, 90, 16, 185185185, 1851851851851851851852330321251⟩,
    ⟨(2, 0, 1, 125923073040), 69, 15, 32, 45, 9, 851851851, 85185185185185185185186739791025⟩,
    ⟨(2, 1, 0, 176872509360), 69, 69, 35, 41, 7, 851851851, 85185185185185185185185187368796411⟩,
    ⟨(2, 0, 2, 102284882136), 69, 69, 32, 45, 9, 851851851, 85185185185185185185186447961507⟩,
    ⟨(2, 1, 1, 287340252048), 33, 69, 32, 45, 9, 407407407, 40740740740740740740744288151259⟩,
    ⟨(2, 2, 0, 201800155416), 0, 33, 30, 1026, 182, 0, 2491359943⟩,
    ⟨(3, 0, 0, -2840597280), 18, 0, 31, 90, 16, 222222222, 2222222222222222222222187153120⟩,
    ⟨(3, 0, 1, -4614724704), 39, 18, 32, 45, 9, 481481481, 48148148148148148148148091176238⟩,
    ⟨(3, 1, 0, -6481877536), 49, 39, 30, 1168, 207, 604938271, 604938271604938271604858248425⟩]

private theorem certFourValid : certFour.valid := by decide

private theorem certFourTerms : allTerms certFour.topTerm certFour.blocks =
    powerFourTerms := by decide

/-- The parameter u starts at zero, corresponding to t = u + 5. -/
def candidate (u : Nat) : Nat := certOne.quotient u

def numerator (u : Nat) : Int :=
  94*highPower u - 1951*middlePower u - 1389*lowPower u - 855

theorem candidate_numerator (u : Nat) :
    3*(candidate u : Int) = numerator u := by
  have h := certOne.quotient_eq certOneValid u
  rw [certOneTerms, powerOneExpansion, pow_one] at h
  exact h

theorem candidate_closed_form (u : Nat) :
    3*(candidate u : Int) =
      94*10^(11820+2088*u) - 1951*10^(1278+225*u) - 1389*10^(841+144*u) - 855 := by
  simpa only [numerator, highPower, middlePower, lowPower] using candidate_numerator u

private theorem pow_quotient {u power : Nat} {c : Certificate}
    (hq : c.q = 3^power)
    (he : (c.q : Int)*c.quotient u = numerator u ^ power) :
    c.quotient u = candidate u ^ power := by
  rw [← candidate_numerator u, mul_pow, hq, Nat.cast_pow, Nat.cast_ofNat] at he
  have hc : (3 : Int)^power ≠ 0 := pow_ne_zero _ (by decide)
  exact_mod_cast (mul_left_cancel₀ hc he)

private theorem secondQuotient (u : Nat) : certTwo.quotient u = candidate u ^ 2 := by
  apply pow_quotient (by decide)
  have h := certTwo.quotient_eq certTwoValid u
  rwa [certTwoTerms, powerTwoExpansion] at h

private theorem thirdQuotient (u : Nat) : certThree.quotient u = candidate u ^ 3 := by
  apply pow_quotient (by decide)
  have h := certThree.quotient_eq certThreeValid u
  rwa [certThreeTerms, powerThreeExpansion] at h

private theorem fourthQuotient (u : Nat) : certFour.quotient u = candidate u ^ 4 := by
  apply pow_quotient (by decide)
  have h := certFour.quotient_eq certFourValid u
  rwa [certFourTerms, powerFourExpansion] at h

theorem second_digitSum (u : Nat) :
    decimalDigitSum (candidate u ^ 2) = 158167+27945*u := by
  rw [← secondQuotient]
  exact certTwo.quotient_digitSum certTwoValid u (by decide +kernel) (by decide +kernel)

theorem third_digitSum (u : Nat) :
    decimalDigitSum (candidate u ^ 3) = 158167+27945*u := by
  rw [← thirdQuotient]
  exact certThree.quotient_digitSum certThreeValid u (by decide +kernel) (by decide +kernel)

theorem fourth_digitSum (u : Nat) :
    decimalDigitSum (candidate u ^ 4) = 158167+27945*u := by
  rw [← fourthQuotient]
  exact certFour.quotient_digitSum certFourValid u (by decide +kernel) (by decide +kernel)

private theorem pow_mod_ten (n : Nat) (h : n ≠ 0) : (10 ^ n : Nat) % 10 = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [pow_succ, Nat.mul_mod]
  simp

private theorem quotientValue_mod (top u : Nat) (b : Block) (bs : List Block)
    (h : b.phase ≠ 0) :
    quotientValue top u (b::bs) % 10 = b.tail % 10 := by
  have hw : b.width u ≠ 0 := by unfold Block.width; omega
  conv_lhs => rw [quotientValue, Nat.add_mod, Nat.mul_mod, pow_mod_ten _ hw]
  simp only [mul_zero, Nat.zero_mod, zero_add, Nat.mod_mod]
  rw [Block.value, Nat.add_mod, Nat.mul_mod, pow_mod_ten _ h]
  simp

theorem candidate_lastDigit (u : Nat) : candidate u % 10 = 5 := by
  unfold candidate Certificate.quotient
  rw [show certOne.blocks = (certOne.blocks.head (by decide)) :: certOne.blocks.tail by rfl,
    quotientValue_mod _ _ _ _ (by decide)]
  decide

/-- Infinitely many A397524 terms have no trailing zero. -/
theorem infinite_digitSum_equal_powers :
    Set.Infinite {n : Nat | n % 10 ≠ 0 ∧
      (Nat.digits 10 (n^2)).sum = (Nat.digits 10 (n^3)).sum ∧
      (Nat.digits 10 (n^2)).sum = (Nat.digits 10 (n^4)).sum} :=
  infinite_of_family candidate candidate_lastDigit second_digitSum third_digitSum fourth_digitSum

end FrontierMath.OeisA397524
