CXX      := g++
CXXFLAGS := -std=c++20 -O3 -pthread -Wall -Wextra
NATIVE   := -march=native
TARGET   := concat_hunt
SRC      := concat_hunt.cpp

.PHONY: all portable static test clean

all: $(TARGET)

$(TARGET): $(SRC)
	$(CXX) $(CXXFLAGS) $(NATIVE) $(SRC) -o $(TARGET)

portable: $(SRC)
	$(CXX) $(CXXFLAGS) -mtune=generic $(SRC) -o $(TARGET)

static: $(SRC)
	$(CXX) $(CXXFLAGS) -mtune=generic -static $(SRC) -o $(TARGET)

test: $(TARGET)
	./$(TARGET) --selftest

clean:
	rm -f $(TARGET)
