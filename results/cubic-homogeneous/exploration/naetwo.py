from random import random,seed
from math import *
from itertools import product
def val(a,b):
 x,y=(a**3,b**3)
 s=(x+y+1)/3
 t=(x*y+x+y)/3
 return ((s**4+t**4)/2)/(((a**4+1)/2*(b**4+1)/2)**3)
def g(x,y):
 u,v=1+x,1+y
 return val(u,1/v)
def h(x,y):
 u,v=1+x,1+y
 return val(u,v)
for f in (g,h):
 print(max((f(x/100,y/100),x,y)for x in range(151)for y in range(151)))
seed(214)
for f in (g,h):
 print(max((f(x,y),x,y)for x,y in [(10**(random()*5-3),10**(random()*5-3))for _ in range(3000)]))
