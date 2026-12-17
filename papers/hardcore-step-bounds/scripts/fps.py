"""Independent rational checks for the FPS comparison and the uniform budget."""
from fractions import Fraction as F


def check():
    if not __debug__:
        raise SystemExit("Use Python without -O for exact checks")
    # Integral of x^4(1-x)^4/(1+x^2) from 0 to 1 equals 22/7 - pi.
    # Verify the numerator after polynomial division, low order first.
    quotient = [4, 0, -4, 0, 5, -4, 1]
    coefficients = [0] * 9
    for j, value in enumerate(quotient):
        coefficients[j] += value
        coefficients[j+2] += value
    coefficients[0] -= 4
    assert coefficients == [0, 0, 0, 0, 1, -4, 6, -4, 1]
    pi_hi = sum(F(v, j+1) for j, v in enumerate(quotient))
    assert pi_hi == F(22, 7)
    root3_lo = F(173, 100)
    assert root3_lo**2 < 3
    q2_lo = 3*root3_lo/(4*pi_hi)
    # q_3 from integrating 3 r^2 times one minus the three-dimensional overlap.
    q3 = 3*(F(3, 4)/4 - F(1, 16)/6)
    assert q3 == F(17, 32)
    fps_cap = F(524, 1000)
    assert 2*q2_lo > (1/fps_cap - 1)**2
    assert 2*q3 > (1/fps_cap - 1)**2

    # Independent from the log(8) expansion used in stepA.py.
    # Compute log 8 = 3 log 2 by the series in 1/3 with a geometric tail.
    u = F(1, 3)
    count = 13
    log8_hi = 6*(sum(u**(2*j+1)/(2*j+1) for j in range(count))
                 + u**(2*count+1)/((2*count+1)*(1-u**2)))
    m_hi = (35 + 2*log8_hi)/98
    target = F(52536, 100000)
    h = F(7, 8)
    r = target/h
    assert 0 < r < 1 and 0 < m_hi < F(1, 2)
    assert 1-r-m_hi > F(81, 10**7)
    assert fps_cap < target < h*(1-m_hi)
    print(f"q_2 > {q2_lo}, q_3 = {q3}")
    print("FPS criterion < 0.524 < 0.52536 for d >= 2 using the monotonicity proof.")
    print(f"Dimension-free slack with A=0 exceeds {1-r-m_hi}.")
    print("OK")


if __name__ == "__main__":
    check()
