"""Rational certificates for the switching boundary."""
# Standard Library
from fractions import Fraction as Q

# First Party
from ouropen_emit import Emitter


def defect(t, w, j):
    p = t / (1 + t*t)
    q, h = 1-p, 1-2*p

    def gain(x):
        if x <= 0:
            return Q(0)
        k = int(x)
        r = p/q
        return (k - p/h*(1-r**k) + (x-k)*(1-r**(k+1))) / h

    end = 0
    while w(end) < j+1:
        end += 1
    row = [Q(0)] * (end+1)
    for i in range(1, j+2):
        for a in reversed(range(end)):
            loss = min(1, max(0, i-w(a)))
            row[a] = loss + q*row[a] + p*row[a+1]
    return j + p*(gain(w(j+1)) + gain(w(j)-1) - row[0]) - gain(w(j))


def lower(j):
    return [0, Q(3, 5), Q(13, 10)][j] if j < 3 else Q(3*j+1, 5)


def upper(j):
    offsets = [0, 45, 75, 97, 109, 117, 123, 127, 130, 133, 135,
               138, 141, 146, 156]
    return Q(17*j, 27) + (Q(offsets[j], 400) if j < 15 else Q(11, 25))


out = Emitter()
out.check('lower solution', all(defect(Q(2, 5), lower, j) > 0
                                for j in range(1, 4)))
out.check('upper solution', all(defect(Q(10, 27), upper, j) < 0
                                for j in range(1, 15)))
out.check('off line', upper(9) < 6 and 27*6 < 17*9+10)
out.emit('margin', 6-upper(9))
out.save()
